use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use crate::emit_lean::emit_lean;
use crate::ir::SpineGraph;
use crate::passes::{resolve_roots, run_all_passes};

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}

fn is_lean_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_' || c == 'α' || c == 'β' || c == 'γ'
}

fn is_lean_ident_cont(c: char) -> bool {
    c.is_alphanumeric()
        || c == '_'
        || c == '\''
        || c == '.'
        || c == '₀'
        || c == '₁'
        || c == '₂'
        || c == '₃'
        || c == '₄'
        || c == '₅'
        || c == '₆'
        || c == '₇'
        || c == '₈'
        || c == '₉'
        || c == 'ᵢ'
        || c == 'ⱼ'
        || c == 'ₖ'
        || c == 'ₙ'
        || c == 'ₘ'
        || (!c.is_ascii() && !c.is_whitespace() && !matches!(c, '→' | '←' | '↔' | '∀' | '∃' | 'λ' | '⟨' | '⟩' | '⟪' | '⟫' | '≤' | '≥' | '≠' | '∧' | '∨' | '¬' | '×' | '∘' | '⊢' | '▸' | '∙'))
}

fn is_lean_ident_char(c: char) -> bool {
    is_lean_ident_start(c) || is_lean_ident_cont(c)
}

/// Strip Lean 4 line comments (`--`) and nested block comments (`/- ... -/`) from a single line,
/// updating `comment_depth` across lines. Returns the code-only slice/string for this line.
fn strip_lean_comments_line(line: &str, comment_depth: &mut u32) -> String {
    let bytes = line.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut out = String::with_capacity(len);
    let mut in_string = false;

    while i < len {
        if *comment_depth > 0 {
            if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                *comment_depth += 1;
                i += 2;
            } else if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                *comment_depth -= 1;
                i += 2;
            } else {
                // Advance one UTF-8 char
                let ch_len = line[i..].chars().next().map(|c| c.len_utf8()).unwrap_or(1);
                i += ch_len;
            }
            continue;
        }

        if in_string {
            let ch = line[i..].chars().next().unwrap();
            out.push(ch);
            if ch == '\\' && i + 1 < len {
                let next_ch = line[i + 1..].chars().next().unwrap();
                out.push(next_ch);
                i += 1 + next_ch.len_utf8();
            } else {
                if ch == '"' {
                    in_string = false;
                }
                i += ch.len_utf8();
            }
            continue;
        }

        if i + 1 < len && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            break;
        }
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            *comment_depth += 1;
            i += 2;
            continue;
        }
        let ch = line[i..].chars().next().unwrap();
        if ch == '"' {
            in_string = true;
        }
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ParsedDeclKind {
    Thm,
    Def,
}

#[derive(Clone, Debug)]
struct ParsedDecl {
    file_idx: usize,
    short_name: String,
    kind: ParsedDeclKind,
    code_lines: usize,
    norm_sig: String,
    norm_body: String,
}

struct FileStats {
    rel_path: String,
    total_lines: usize,
    nonblank_lines: usize,
    code_lines: usize,
    comment_blank_lines: usize,
    total_bytes: u64,
    theorem_count: usize,
    def_count: usize,
    inductive_struct_count: usize,
    with_unfolding_all_count: usize,
    set_option_count: usize,
    import_lines: usize,
    imports: Vec<String>,
    code_lines_vec: Vec<String>,
}

fn collect_lean_files(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let entries = fs::read_dir(&dir)
            .map_err(|e| format!("failed to read dir {}: {}", dir.display(), e))?;
        for entry_res in entries {
            let entry = entry_res
                .map_err(|e| format!("failed to read dir entry in {}: {}", dir.display(), e))?;
            let path = entry.path();
            let file_type = entry
                .file_type()
                .map_err(|e| format!("failed to get file type for {}: {}", path.display(), e))?;
            if file_type.is_dir() {
                if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                    if matches!(name, ".lake" | ".git" | "build" | "target") {
                        continue;
                    }
                }
                stack.push(path);
            } else if file_type.is_file()
                && path.extension().and_then(|e| e.to_str()) == Some("lean")
            {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}

fn parse_lakefile_src_dir(repo_dir: &Path) -> Option<String> {
    let toml_path = repo_dir.join("lakefile.toml");
    let content = fs::read_to_string(toml_path).ok()?;
    for line in content.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("srcDir") {
            let rest = rest.trim_start();
            if let Some(val) = rest.strip_prefix('=') {
                let val = val.trim().trim_matches('"').trim_matches('\'');
                if !val.is_empty() && val != "." && val != ".." {
                    return Some(val.trim_matches('/').trim_matches('\\').to_string());
                }
            }
        }
    }
    None
}

fn strip_decl_modifiers(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        if s.starts_with("@[") {
            if let Some(end) = s.find(']') {
                s = &s[end + 1..];
                continue;
            }
        }
        let mut matched = false;
        for kw in [
            "private ",
            "protected ",
            "noncomputable ",
            "partial ",
            "unsafe ",
            "scoped ",
            "local ",
        ] {
            if s.starts_with(kw) {
                s = &s[kw.len()..];
                matched = true;
                break;
            }
        }
        if !matched {
            break;
        }
    }
    s.trim_start()
}

fn starts_with_kw(s: &str, kw: &str) -> bool {
    if let Some(rest) = s.strip_prefix(kw) {
        rest.is_empty() || rest.starts_with(|c: char| c.is_whitespace() || c == '.' || c == '{')
    } else {
        false
    }
}

fn parse_import_line(code_line: &str) -> Option<Vec<String>> {
    let trimmed = code_line.trim_start();
    let rest = trimmed
        .strip_prefix("import ")
        .or_else(|| trimmed.strip_prefix("public import "))
        .or_else(|| trimmed.strip_prefix("private import "))?;
    let mods: Vec<String> = rest
        .split_whitespace()
        .filter(|tok| !tok.is_empty())
        .map(|tok| tok.to_string())
        .collect();
    if mods.is_empty() {
        None
    } else {
        Some(mods)
    }
}

fn scan_file(path: &Path, rel_path: String) -> Result<FileStats, String> {
    let bytes = fs::read(path).map_err(|e| format!("failed to read {}: {}", path.display(), e))?;
    let total_bytes = bytes.len() as u64;
    let text = String::from_utf8_lossy(&bytes);

    let mut total_lines = 0usize;
    let mut nonblank_lines = 0usize;
    let mut code_lines = 0usize;
    let mut comment_blank_lines = 0usize;
    let mut theorem_count = 0usize;
    let mut def_count = 0usize;
    let mut inductive_struct_count = 0usize;
    let mut with_unfolding_all_count = 0usize;
    let mut set_option_count = 0usize;
    let mut import_lines = 0usize;
    let mut imports = Vec::new();
    let mut code_lines_vec = Vec::new();

    let mut comment_depth = 0u32;
    for raw_line in text.lines() {
        total_lines += 1;
        if !raw_line.trim().is_empty() {
            nonblank_lines += 1;
        }
        let code = strip_lean_comments_line(raw_line, &mut comment_depth);
        let trimmed = code.trim();
        if trimmed.is_empty() {
            comment_blank_lines += 1;
            code_lines_vec.push(String::new());
            continue;
        }
        code_lines += 1;

        if let Some(mods) = parse_import_line(trimmed) {
            import_lines += 1;
            imports.extend(mods);
        }
        if trimmed.starts_with("set_option ") {
            set_option_count += 1;
        }
        if trimmed.contains("with_unfolding_all") {
            with_unfolding_all_count += trimmed.matches("with_unfolding_all").count();
        }

        let after_mods = strip_decl_modifiers(trimmed);
        if starts_with_kw(after_mods, "theorem") || starts_with_kw(after_mods, "lemma") {
            theorem_count += 1;
        } else if starts_with_kw(after_mods, "def") || starts_with_kw(after_mods, "abbrev") {
            def_count += 1;
        } else if starts_with_kw(after_mods, "inductive")
            || starts_with_kw(after_mods, "structure")
            || starts_with_kw(after_mods, "class")
        {
            inductive_struct_count += 1;
        }

        code_lines_vec.push(code);
    }

    Ok(FileStats {
        rel_path,
        total_lines,
        nonblank_lines,
        code_lines,
        comment_blank_lines,
        total_bytes,
        theorem_count,
        def_count,
        inductive_struct_count,
        with_unfolding_all_count,
        set_option_count,
        import_lines,
        imports,
        code_lines_vec,
    })
}

fn is_top_level_boundary(code_line: &str) -> bool {
    if code_line.starts_with(char::is_whitespace) {
        return false;
    }
    let trimmed = code_line.trim_start();
    if trimmed.is_empty() {
        return false;
    }
    let after = strip_decl_modifiers(trimmed);
    for kw in [
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "inductive",
        "structure",
        "class",
        "instance",
        "axiom",
        "opaque",
        "namespace",
        "section",
        "end",
        "variable",
        "open",
        "set_option",
        "attribute",
        "import",
        "public",
        "universe",
        "macro",
        "syntax",
        "elab",
        "#",
    ] {
        if starts_with_kw(after, kw) || (kw == "#" && after.starts_with('#')) {
            return true;
        }
    }
    false
}

fn normalize_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_ws = true;
    for ch in s.chars() {
        if ch.is_whitespace() {
            if !prev_ws {
                out.push(' ');
                prev_ws = true;
            }
        } else {
            out.push(ch);
            prev_ws = false;
        }
    }
    if out.ends_with(' ') {
        out.pop();
    }
    out
}

/// Find top-level `:=` (outside parentheses/brackets/braces).
fn find_top_level_assign(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = (depth - 1).max(0),
            b':' if depth == 0 && bytes[i + 1] == b'=' => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

fn parse_decl_header(code_line: &str) -> Option<(ParsedDeclKind, String, String)> {
    let trimmed = code_line.trim_start();
    let after = strip_decl_modifiers(trimmed);
    let (kind, kw_len) = if starts_with_kw(after, "theorem") {
        (ParsedDeclKind::Thm, "theorem".len())
    } else if starts_with_kw(after, "lemma") {
        (ParsedDeclKind::Thm, "lemma".len())
    } else if starts_with_kw(after, "def") {
        (ParsedDeclKind::Def, "def".len())
    } else if starts_with_kw(after, "abbrev") {
        (ParsedDeclKind::Def, "abbrev".len())
    } else {
        return None;
    };
    let rest = after[kw_len..].trim_start();
    // Skip optional universe params .{...} or extract name
    let name: String = rest.chars().take_while(|&c| is_lean_ident_char(c)).collect();
    if name.is_empty() {
        return None;
    }
    let after_name = rest[name.len()..].to_string();
    Some((kind, name, after_name))
}

fn extract_decls_from_file(file_idx: usize, stats: &FileStats) -> Vec<ParsedDecl> {
    let mut decls = Vec::new();
    let lines = &stats.code_lines_vec;
    let n = lines.len();
    let mut i = 0;

    while i < n {
        let line = &lines[i];
        if line.trim().is_empty() {
            i += 1;
            continue;
        }
        if let Some((kind, name, after_name)) = parse_decl_header(line) {
            let mut block_lines = vec![after_name];
            let mut code_count = 1usize;
            let mut j = i + 1;
            while j < n {
                let next_line = &lines[j];
                if !next_line.trim().is_empty() && is_top_level_boundary(next_line) {
                    break;
                }
                if !next_line.trim().is_empty() {
                    code_count += 1;
                    block_lines.push(next_line.clone());
                }
                j += 1;
            }
            let joined = block_lines.join(" ");
            let (sig_raw, body_raw) = if let Some(pos) = find_top_level_assign(&joined) {
                (&joined[..pos], &joined[pos + 2..])
            } else {
                (joined.as_str(), "")
            };
            let norm_sig = normalize_ws(sig_raw);
            let norm_body = normalize_ws(body_raw);
            let short_name = name.rsplit('.').next().unwrap_or(&name).to_string();
            decls.push(ParsedDecl {
                file_idx,
                short_name,
                kind,
                code_lines: code_count,
                norm_sig,
                norm_body,
            });
            i = j;
        } else {
            i += 1;
        }
    }
    decls
}

fn count_ident_occurrences(files: &[FileStats], reachable: &[bool]) -> HashMap<String, u32> {
    let mut counts: HashMap<String, u32> = HashMap::new();
    for (idx, f) in files.iter().enumerate() {
        if !reachable[idx] {
            continue;
        }
        for line in &f.code_lines_vec {
            if line.is_empty() {
                continue;
            }
            let mut chars = line.char_indices().peekable();
            while let Some((start, ch)) = chars.next() {
                if is_lean_ident_start(ch) {
                    let mut end = start + ch.len_utf8();
                    while let Some(&(next_i, next_ch)) = chars.peek() {
                        if is_lean_ident_cont(next_ch) {
                            end = next_i + next_ch.len_utf8();
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    let tok = &line[start..end];
                    *counts.entry(tok.to_string()).or_insert(0) += 1;
                    if let Some(short) = tok.rsplit('.').next() {
                        if short != tok {
                            *counts.entry(short.to_string()).or_insert(0) += 1;
                        }
                    }
                }
            }
        }
    }
    counts
}

fn read_spine_reduction_factor(path: &str) -> Result<f64, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read spine report {}: {}", path, e))?;
    let extract_num = |key: &str| -> Option<f64> {
        let pat = format!("\"{}\"", key);
        let pos = text.find(&pat)?;
        let after = &text[pos + pat.len()..];
        let colon = after.find(':')?;
        let val_str = after[colon + 1..].trim_start();
        let num_str: String = val_str
            .chars()
            .take_while(|c| c.is_ascii_digit() || *c == '.')
            .collect();
        num_str.parse::<f64>().ok()
    };
    let init_thms = extract_num("initial_thms").or_else(|| extract_num("initial_decls"));
    let final_thms = extract_num("final_thms").or_else(|| extract_num("final_decls"));
    match (init_thms, final_thms) {
        (Some(i), Some(f)) if i > 0.0 => Ok((1.0 - f / i).clamp(0.0, 0.99)),
        _ => Err(format!(
            "could not extract initial_thms/final_thms from {}",
            path
        )),
    }
}

pub fn run_rh_audit_cli(args: &[String]) -> i32 {
    if args.is_empty() {
        eprintln!(
            "Usage: sbir-spine rh-audit <repo_dir> [--entry <Main.lean>] [--spine-report <rh_spine_report.json>] [--out-json <out.json>]"
        );
        return 2;
    }

    let repo_dir = Path::new(&args[0]);
    if !repo_dir.exists() {
        eprintln!("repo_dir does not exist: {}", repo_dir.display());
        return 1;
    }

    let mut entries: Vec<String> = Vec::new();
    let mut spine_report_path: Option<String> = None;
    let mut out_json_path: Option<String> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--entry" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for --entry");
                    return 2;
                }
                for e in args[i].split(',').map(|s| s.trim()).filter(|s| !s.is_empty()) {
                    entries.push(e.to_string());
                }
            }
            "--spine-report" => {
                i += 1;
                spine_report_path = args.get(i).cloned();
            }
            "--out-json" => {
                i += 1;
                out_json_path = args.get(i).cloned();
            }
            other => {
                eprintln!("unknown flag for rh-audit: {}", other);
                return 2;
            }
        }
        i += 1;
    }

    let spine_factor = if let Some(sp) = &spine_report_path {
        match read_spine_reduction_factor(sp) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("warning: {} (using default 0.7504)", e);
                0.7504
            }
        }
    } else {
        0.7504
    };

    let lean_paths = match collect_lean_files(repo_dir) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error walking {}: {}", repo_dir.display(), e);
            return 1;
        }
    };

    let src_dir = parse_lakefile_src_dir(repo_dir);
    let mut file_stats = Vec::with_capacity(lean_paths.len());
    let mut module_to_idx: HashMap<String, usize> = HashMap::with_capacity(lean_paths.len() * 2);

    for (idx, path) in lean_paths.iter().enumerate() {
        let rel = path
            .strip_prefix(repo_dir)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        let stats = match scan_file(path, rel.clone()) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("error scanning {}: {}", path.display(), e);
                return 1;
            }
        };
        file_stats.push(stats);

        let no_ext = rel.strip_suffix(".lean").unwrap_or(&rel);
        let full_mod = no_ext.replace('/', ".");
        module_to_idx.entry(full_mod).or_insert(idx);

        if let Some(after_src) = no_ext.strip_prefix("src/") {
            module_to_idx
                .entry(after_src.replace('/', "."))
                .or_insert(idx);
        }
        if let Some(sd) = &src_dir {
            let prefix = format!("{}/", sd);
            if let Some(after_sd) = no_ext.strip_prefix(&prefix) {
                module_to_idx
                    .entry(after_sd.replace('/', "."))
                    .or_insert(idx);
            }
        }
    }

    let mut total_lines = 0usize;
    let mut nonblank_lines = 0usize;
    let mut code_lines = 0usize;
    let mut comment_blank_lines = 0usize;
    let mut total_bytes = 0u64;
    let mut theorem_count = 0usize;
    let mut def_count = 0usize;
    let mut inductive_struct_count = 0usize;
    let mut with_unfolding_all_count = 0usize;
    let mut set_option_count = 0usize;
    let mut import_lines = 0usize;

    for f in &file_stats {
        total_lines += f.total_lines;
        nonblank_lines += f.nonblank_lines;
        code_lines += f.code_lines;
        comment_blank_lines += f.comment_blank_lines;
        total_bytes += f.total_bytes;
        theorem_count += f.theorem_count;
        def_count += f.def_count;
        inductive_struct_count += f.inductive_struct_count;
        with_unfolding_all_count += f.with_unfolding_all_count;
        set_option_count += f.set_option_count;
        import_lines += f.import_lines;
    }

    // Resolve entry files for BFS
    let mut entry_indices: Vec<usize> = Vec::new();
    let mut entry_names_used: Vec<String> = Vec::new();

    if !entries.is_empty() {
        for ent in &entries {
            let ent_norm = ent.replace('\\', "/");
            let mut found = None;
            for (idx, f) in file_stats.iter().enumerate() {
                if f.rel_path == ent_norm
                    || f.rel_path.ends_with(&format!("/{}", ent_norm))
                    || f.rel_path == format!("src/{}", ent_norm)
                {
                    found = Some(idx);
                    break;
                }
            }
            if found.is_none() {
                let mod_key = ent_norm.strip_suffix(".lean").unwrap_or(&ent_norm).replace('/', ".");
                found = module_to_idx.get(&mod_key).copied();
            }
            if let Some(idx) = found {
                if !entry_indices.contains(&idx) {
                    entry_indices.push(idx);
                    entry_names_used.push(file_stats[idx].rel_path.clone());
                }
            } else {
                eprintln!("warning: entry '{}' not found in {}", ent, repo_dir.display());
            }
        }
    } else {
        for candidate in [
            "src/Main.lean",
            "Main.lean",
            "Challenge.lean",
            "src/Statements.lean",
            "Statements.lean",
        ] {
            if let Some(idx) = file_stats.iter().position(|f| f.rel_path == candidate) {
                entry_indices.push(idx);
                entry_names_used.push(file_stats[idx].rel_path.clone());
            }
        }
    }

    let mut reachable = vec![false; file_stats.len()];
    if entry_indices.is_empty() {
        // Fallback: treat all files as reachable if no entry points exist
        reachable.fill(true);
    } else {
        let mut q = VecDeque::new();
        for &idx in &entry_indices {
            if !reachable[idx] {
                reachable[idx] = true;
                q.push_back(idx);
            }
        }
        while let Some(u) = q.pop_front() {
            for imp in &file_stats[u].imports {
                if let Some(&v) = module_to_idx.get(imp) {
                    if !reachable[v] {
                        reachable[v] = true;
                        q.push_back(v);
                    }
                }
            }
        }
    }

    let mut reachable_files = 0usize;
    let mut unreachable_dead_files = 0usize;
    let mut unreachable_dead_lines = 0usize;
    let mut unreachable_dead_code_lines = 0usize;
    for (idx, f) in file_stats.iter().enumerate() {
        if reachable[idx] {
            reachable_files += 1;
        } else {
            unreachable_dead_files += 1;
            unreachable_dead_lines += f.total_lines;
            unreachable_dead_code_lines += f.code_lines;
        }
    }

    // Parse declarations across reachable files
    let mut all_decls = Vec::new();
    for (idx, f) in file_stats.iter().enumerate() {
        if reachable[idx] {
            all_decls.extend(extract_decls_from_file(idx, f));
        }
    }

    let mut sig_groups: HashMap<&str, Vec<usize>> = HashMap::new();
    let mut body_groups: HashMap<&str, Vec<usize>> = HashMap::new();
    for (d_idx, d) in all_decls.iter().enumerate() {
        if !d.norm_sig.is_empty() {
            sig_groups.entry(&d.norm_sig).or_default().push(d_idx);
        }
        if !d.norm_body.is_empty()
            && !matches!(
                d.norm_body.as_str(),
                "sorry"
                    | "by sorry"
                    | "rfl"
                    | "by rfl"
                    | "by simp"
                    | "by omega"
                    | "by ring"
                    | "by linarith"
                    | "by norm_num"
                    | "by decide"
                    | "by trivial"
                    | "by assumption"
            )
        {
            body_groups.entry(&d.norm_body).or_default().push(d_idx);
        }
    }

    let mut dup_sig_flags = vec![false; all_decls.len()];
    let mut duplicate_statement_decls = 0usize;
    let mut duplicate_statement_lines = 0usize;
    for group in sig_groups.values() {
        if group.len() >= 2 {
            for &d_idx in &group[1..] {
                dup_sig_flags[d_idx] = true;
                duplicate_statement_decls += 1;
                duplicate_statement_lines += all_decls[d_idx].code_lines;
            }
        }
    }

    let mut dup_body_flags = vec![false; all_decls.len()];
    let mut duplicate_body_decls = 0usize;
    let mut duplicate_body_lines = 0usize;
    for group in body_groups.values() {
        if group.len() >= 2 {
            for &d_idx in &group[1..] {
                dup_body_flags[d_idx] = true;
                duplicate_body_decls += 1;
                duplicate_body_lines += all_decls[d_idx].code_lines;
            }
        }
    }

    let ident_counts = count_ident_occurrences(&file_stats, &reachable);
    let entry_set: HashSet<usize> = entry_indices.iter().copied().collect();

    let mut thin_wrapper_decls = 0usize;
    let mut thin_wrapper_lines = 0usize;
    let mut single_use_local_theorems = 0usize;
    let mut single_use_local_lines = 0usize;

    let mut dedup_union_lines = 0usize;
    let mut collapse_extra_lines = 0usize;

    for (d_idx, d) in all_decls.iter().enumerate() {
        let is_dup = dup_sig_flags[d_idx] || dup_body_flags[d_idx];
        if is_dup {
            dedup_union_lines += d.code_lines;
        }

        let is_thin = d.code_lines <= 2
            && !d.norm_body.is_empty()
            && d.norm_body != "sorry"
            && d.norm_body != "by sorry";
        if is_thin {
            thin_wrapper_decls += 1;
            thin_wrapper_lines += d.code_lines;
        }

        let occ = ident_counts.get(&d.short_name).copied().unwrap_or(0);
        let is_single_use = d.kind == ParsedDeclKind::Thm
            && !entry_set.contains(&d.file_idx)
            && occ <= 2;
        if is_single_use {
            single_use_local_theorems += 1;
            single_use_local_lines += d.code_lines;
        }

        if !is_dup {
            if is_thin {
                collapse_extra_lines += d.code_lines;
            } else if is_single_use {
                // Inlining a single-use theorem saves its signature/header overhead (at least 1 line)
                collapse_extra_lines += 1;
            }
        }
    }

    let verbose_tactic_lines_reducible =
        with_unfolding_all_count + set_option_count + comment_blank_lines;

    let raw_total_lines = total_lines;
    let raw_code_lines = code_lines;
    let after_dead_cone_lines = raw_code_lines.saturating_sub(unreachable_dead_code_lines);
    let after_dedup_lines = after_dead_cone_lines.saturating_sub(dedup_union_lines);
    let after_wrapper_and_single_use_collapse_lines =
        after_dedup_lines.saturating_sub(collapse_extra_lines);

    let projected_hybrid_spine_lines_low = after_wrapper_and_single_use_collapse_lines;
    let projected_hybrid_spine_lines_high = after_wrapper_and_single_use_collapse_lines;

    let entry_json: Vec<String> = entry_names_used
        .iter()
        .map(|s| format!("\"{}\"", json_escape(s)))
        .collect();

    let json = format!(
        "{{\n  \"repo_dir\": \"{}\",\n  \"entries\": [{}],\n  \"spine_theorem_reduction_factor\": {:.6},\n  \"total_files\": {},\n  \"total_lines\": {},\n  \"nonblank_lines\": {},\n  \"code_lines\": {},\n  \"comment_blank_lines\": {},\n  \"total_bytes\": {},\n  \"theorem_count\": {},\n  \"def_count\": {},\n  \"inductive_struct_count\": {},\n  \"with_unfolding_all_count\": {},\n  \"set_option_count\": {},\n  \"import_lines\": {},\n  \"reachable_files\": {},\n  \"unreachable_dead_files\": {},\n  \"unreachable_dead_lines\": {},\n  \"unreachable_dead_code_lines\": {},\n  \"reachable_parsed_decls\": {},\n  \"duplicate_statement_decls\": {},\n  \"duplicate_statement_lines\": {},\n  \"duplicate_body_decls\": {},\n  \"duplicate_body_lines\": {},\n  \"thin_wrapper_decls\": {},\n  \"thin_wrapper_lines\": {},\n  \"single_use_local_theorems\": {},\n  \"single_use_local_lines\": {},\n  \"verbose_tactic_lines_reducible\": {},\n  \"projected_minimum\": {{\n    \"raw_total_lines\": {},\n    \"raw_code_lines\": {},\n    \"after_dead_cone_lines\": {},\n    \"after_dedup_lines\": {},\n    \"after_wrapper_and_single_use_collapse_lines\": {},\n    \"projected_hybrid_spine_lines_low\": {},\n    \"projected_hybrid_spine_lines_high\": {}\n  }}\n}}\n",
        json_escape(&repo_dir.to_string_lossy()),
        entry_json.join(", "),
        spine_factor,
        file_stats.len(),
        total_lines,
        nonblank_lines,
        code_lines,
        comment_blank_lines,
        total_bytes,
        theorem_count,
        def_count,
        inductive_struct_count,
        with_unfolding_all_count,
        set_option_count,
        import_lines,
        reachable_files,
        unreachable_dead_files,
        unreachable_dead_lines,
        unreachable_dead_code_lines,
        all_decls.len(),
        duplicate_statement_decls,
        duplicate_statement_lines,
        duplicate_body_decls,
        duplicate_body_lines,
        thin_wrapper_decls,
        thin_wrapper_lines,
        single_use_local_theorems,
        single_use_local_lines,
        verbose_tactic_lines_reducible,
        raw_total_lines,
        raw_code_lines,
        after_dead_cone_lines,
        after_dedup_lines,
        after_wrapper_and_single_use_collapse_lines,
        projected_hybrid_spine_lines_low,
        projected_hybrid_spine_lines_high
    );

    if let Some(out_path) = out_json_path {
        if let Some(parent) = Path::new(&out_path).parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        if let Err(e) = fs::write(&out_path, &json) {
            eprintln!("failed to write {}: {}", out_path, e);
            return 1;
        }
    }

    println!("=== RH Line-Floor Audit: {} ===", repo_dir.display());
    println!(
        "Files: {} total ({} reachable, {} dead/unreachable)",
        file_stats.len(),
        reachable_files,
        unreachable_dead_files
    );
    println!(
        "Lines: {} total | {} nonblank | {} code | {} comment/blank ({} bytes)",
        total_lines, nonblank_lines, code_lines, comment_blank_lines, total_bytes
    );
    println!(
        "Decls: {} thms | {} defs | {} inductive/struct | {} imports | {} set_option | {} with_unfolding_all",
        theorem_count,
        def_count,
        inductive_struct_count,
        import_lines,
        set_option_count,
        with_unfolding_all_count
    );
    println!(
        "Dead cone: {} lines ({} code lines) | Dup stmt: {} ({} lines) | Dup body: {} ({} lines)",
        unreachable_dead_lines,
        unreachable_dead_code_lines,
        duplicate_statement_decls,
        duplicate_statement_lines,
        duplicate_body_decls,
        duplicate_body_lines
    );
    println!(
        "Thin wrappers: {} ({} lines) | Single-use thms: {} ({} lines)",
        thin_wrapper_decls, thin_wrapper_lines, single_use_local_theorems, single_use_local_lines
    );
    println!("Projected Minimum .lean Line Count:");
    println!("  raw_total_lines:                             {}", raw_total_lines);
    println!("  raw_code_lines:                              {}", raw_code_lines);
    println!("  after_dead_cone_lines:                       {}", after_dead_cone_lines);
    println!("  after_dedup_lines:                           {}", after_dedup_lines);
    println!(
        "  after_wrapper_and_single_use_collapse_lines: {}",
        after_wrapper_and_single_use_collapse_lines
    );
    println!(
        "  projected_hybrid_spine_lines (low..high):    {} .. {}",
        projected_hybrid_spine_lines_low, projected_hybrid_spine_lines_high
    );

    0
}

// ============================================================================
// hybrid-shrink: Hybrid Term + Tactic .lean Line Minimizer
// ============================================================================

#[derive(Clone, Debug)]
struct EmittedDeclBlock {
    name: String,
    kind: String,
    text: String,
}

fn parse_emitted_lean_blocks(emitted: &str) -> (String, Vec<EmittedDeclBlock>) {
    let mut header_lines = Vec::new();
    let mut blocks = Vec::new();
    let mut cur_name: Option<String> = None;
    let mut cur_kind = String::new();
    let mut cur_lines: Vec<String> = Vec::new();

    for line in emitted.lines() {
        let is_decl_start = line.starts_with("theorem ")
            || line.starts_with("def ")
            || line.starts_with("axiom ")
            || line.starts_with("inductive ");
        if is_decl_start {
            if let Some(name) = cur_name.take() {
                blocks.push(EmittedDeclBlock {
                    name,
                    kind: cur_kind.clone(),
                    text: cur_lines.join("\n"),
                });
                cur_lines.clear();
            }
            let mut parts = line.split_whitespace();
            let kw = parts.next().unwrap_or("");
            let raw_name = parts.next().unwrap_or("");
            let clean_name = raw_name.split(".{").next().unwrap_or(raw_name).to_string();
            cur_kind = kw.to_string();
            cur_name = Some(clean_name);
            cur_lines.push(line.to_string());
        } else if cur_name.is_some() {
            cur_lines.push(line.to_string());
        } else {
            header_lines.push(line.to_string());
        }
    }
    if let Some(name) = cur_name.take() {
        blocks.push(EmittedDeclBlock {
            name,
            kind: cur_kind,
            text: cur_lines.join("\n"),
        });
    }

    (header_lines.join("\n"), blocks)
}

fn extract_source_decl_blocks(src: &str) -> HashMap<String, String> {
    let mut map = HashMap::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut comment_depth = 0u32;
    let mut ns_stack: Vec<String> = Vec::new();
    let mut i = 0;

    while i < lines.len() {
        let raw = lines[i];
        let code = strip_lean_comments_line(raw, &mut comment_depth);
        let trimmed = code.trim();
        if let Some(ns_rest) = trimmed.strip_prefix("namespace ") {
            let ns = ns_rest.trim().to_string();
            ns_stack.push(ns);
            i += 1;
            continue;
        }
        if let Some(end_rest) = trimmed.strip_prefix("end ") {
            let end_ns = end_rest.trim();
            if let Some(last) = ns_stack.last() {
                if last == end_ns {
                    ns_stack.pop();
                }
            }
            i += 1;
            continue;
        }
        if let Some((_, short_name, _)) = parse_decl_header(&code) {
            let mut block = vec![raw.to_string()];
            let mut j = i + 1;
            let mut tmp_depth = comment_depth;
            while j < lines.len() {
                let next_raw = lines[j];
                let next_code = strip_lean_comments_line(next_raw, &mut tmp_depth);
                if !next_code.trim().is_empty() && is_top_level_boundary(&next_code) {
                    break;
                }
                block.push(next_raw.to_string());
                j += 1;
            }
            while block.last().map(|l| l.trim().is_empty()).unwrap_or(false) {
                block.pop();
            }
            let block_text = block.join("\n");
            let full_name = if ns_stack.is_empty() {
                short_name.clone()
            } else {
                format!("{}.{}", ns_stack.join("."), short_name)
            };
            map.insert(full_name, block_text.clone());
            map.entry(short_name).or_insert(block_text);
            comment_depth = tmp_depth;
            i = j;
        } else {
            i += 1;
        }
    }

    map
}

fn count_nonblank_lines(s: &str) -> usize {
    s.lines().filter(|l| !l.trim().is_empty()).count()
}

fn block_references_eliminated(
    block: &str,
    self_name: &str,
    all_graph_names: &HashSet<String>,
    surviving_names: &HashSet<String>,
) -> bool {
    let self_short = self_name.rsplit('.').next().unwrap_or(self_name);
    let mut comment_depth = 0u32;
    for line in block.lines() {
        let code = strip_lean_comments_line(line, &mut comment_depth);
        let mut chars = code.char_indices().peekable();
        while let Some((start, ch)) = chars.next() {
            if is_lean_ident_start(ch) {
                let mut end = start + ch.len_utf8();
                while let Some(&(next_i, next_ch)) = chars.peek() {
                    if is_lean_ident_cont(next_ch) {
                        end = next_i + next_ch.len_utf8();
                        chars.next();
                    } else {
                        break;
                    }
                }
                let tok = &code[start..end];
                if tok == self_name || tok == self_short {
                    continue;
                }
                if all_graph_names.contains(tok) && !surviving_names.contains(tok) {
                    return true;
                }
            }
        }
    }
    false
}

pub fn run_hybrid_shrink_cli(args: &[String]) -> i32 {
    if args.len() < 2 {
        eprintln!(
            "Usage: sbir-spine hybrid-shrink <in.lean> <in.ndjson> [--roots r1,r2] [--out-lean out.lean] [--report rep.json]"
        );
        return 2;
    }

    let in_lean_path = &args[0];
    let in_ndjson_path = &args[1];
    let mut root_names: Vec<String> = Vec::new();
    let mut out_lean_path: Option<String> = None;
    let mut out_report_path: Option<String> = None;

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--roots" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for --roots");
                    return 2;
                }
                for r in args[i].split(',').map(|s| s.trim()).filter(|s| !s.is_empty()) {
                    root_names.push(r.to_string());
                }
            }
            "--out-lean" => {
                i += 1;
                out_lean_path = args.get(i).cloned();
            }
            "--report" => {
                i += 1;
                out_report_path = args.get(i).cloned();
            }
            other => {
                eprintln!("unknown flag for hybrid-shrink: {}", other);
                return 2;
            }
        }
        i += 1;
    }

    let lean_src = match fs::read_to_string(in_lean_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("failed to read {}: {}", in_lean_path, e);
            return 1;
        }
    };
    let ndjson_src = match fs::read_to_string(in_ndjson_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("failed to read {}: {}", in_ndjson_path, e);
            return 1;
        }
    };

    let mut graph = match SpineGraph::from_ndjson(&ndjson_src) {
        Ok(g) => g,
        Err(e) => {
            eprintln!("failed to parse NDJSON {}: {}", in_ndjson_path, e);
            return 1;
        }
    };

    let mut all_graph_names: HashSet<String> = HashSet::new();
    for d in &graph.decls {
        all_graph_names.insert(d.name.clone());
        if let Some(short) = d.name.rsplit('.').next() {
            all_graph_names.insert(short.to_string());
        }
    }

    let roots = match resolve_roots(&graph, &root_names) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("root resolution error: {}", e);
            return 1;
        }
    };

    let collapse_rep = run_all_passes(&mut graph, &roots, None);
    let pure_term_lean = match emit_lean(&graph) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("emit_lean error: {}", e);
            return 1;
        }
    };
    let (header, emitted_blocks) = parse_emitted_lean_blocks(&pure_term_lean);
    let source_blocks = extract_source_decl_blocks(&lean_src);

    let mut surviving_names: HashSet<String> = HashSet::new();
    for b in &emitted_blocks {
        surviving_names.insert(b.name.clone());
        if let Some(short) = b.name.rsplit('.').next() {
            surviving_names.insert(short.to_string());
        }
    }

    let mut hybrid_out = String::new();
    hybrid_out.push_str(header.trim_end());
    hybrid_out.push_str("\n\n");

    let mut decl_reports = Vec::new();
    let mut tactic_chosen = 0usize;
    let mut term_chosen = 0usize;

    for b in &emitted_blocks {
        let term_lines = count_nonblank_lines(&b.text);
        let short = b.name.rsplit('.').next().unwrap_or(&b.name);
        let orig_opt = source_blocks
            .get(&b.name)
            .or_else(|| source_blocks.get(short));

        let (chosen_mode, chosen_text, orig_lines_val) = if let Some(orig_text) = orig_opt {
            let orig_lines = count_nonblank_lines(orig_text);
            let refs_dead =
                block_references_eliminated(orig_text, &b.name, &all_graph_names, &surviving_names);
            if !refs_dead && orig_lines < term_lines {
                tactic_chosen += 1;
                ("tactic", orig_text.as_str(), Some(orig_lines))
            } else {
                term_chosen += 1;
                ("term", b.text.as_str(), Some(orig_lines))
            }
        } else {
            term_chosen += 1;
            ("term", b.text.as_str(), None)
        };

        let chosen_lines = count_nonblank_lines(chosen_text);
        hybrid_out.push_str(chosen_text.trim_end());
        hybrid_out.push_str("\n\n");

        let orig_json = match orig_lines_val {
            Some(v) => v.to_string(),
            None => "null".to_string(),
        };
        decl_reports.push(format!(
            "    {{\"name\": \"{}\", \"kind\": \"{}\", \"chosen\": \"{}\", \"orig_nonblank_lines\": {}, \"term_nonblank_lines\": {}, \"chosen_nonblank_lines\": {}}}",
            json_escape(&b.name),
            json_escape(&b.kind),
            chosen_mode,
            orig_json,
            term_lines,
            chosen_lines
        ));
    }

    if let Some(out_path) = &out_lean_path {
        if let Some(parent) = Path::new(out_path).parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        if let Err(e) = fs::write(out_path, &hybrid_out) {
            eprintln!("failed to write {}: {}", out_path, e);
            return 1;
        }
    }

    let orig_total_lines = lean_src.lines().count();
    let orig_nonblank_lines = count_nonblank_lines(&lean_src);
    let pure_term_nonblank_lines = count_nonblank_lines(&pure_term_lean);
    let hybrid_nonblank_lines = count_nonblank_lines(&hybrid_out);

    let rep_json = format!(
        "{{\n  \"in_lean\": \"{}\",\n  \"in_ndjson\": \"{}\",\n  \"initial_decls\": {},\n  \"surviving_decls\": {},\n  \"tactic_chosen\": {},\n  \"term_chosen\": {},\n  \"original_total_lines\": {},\n  \"original_nonblank_lines\": {},\n  \"pure_term_nonblank_lines\": {},\n  \"hybrid_nonblank_lines\": {},\n  \"declarations\": [\n{}\n  ]\n}}\n",
        json_escape(in_lean_path),
        json_escape(in_ndjson_path),
        collapse_rep.initial_decls,
        emitted_blocks.len(),
        tactic_chosen,
        term_chosen,
        orig_total_lines,
        orig_nonblank_lines,
        pure_term_nonblank_lines,
        hybrid_nonblank_lines,
        decl_reports.join(",\n")
    );

    if let Some(rep_path) = &out_report_path {
        if let Some(parent) = Path::new(rep_path).parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        if let Err(e) = fs::write(rep_path, &rep_json) {
            eprintln!("failed to write report {}: {}", rep_path, e);
            return 1;
        }
    } else {
        print!("{}", rep_json);
    }

    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_strip_lean_comments_nested_and_unicode() {
        let mut depth = 0u32;
        let l1 = strip_lean_comments_line("theorem foo₂ : True := /- outer /- inner -/", &mut depth);
        assert_eq!(depth, 1);
        assert_eq!(l1.trim(), "theorem foo₂ : True :=");
        let l2 = strip_lean_comments_line("still comment -/ by trivial -- tail", &mut depth);
        assert_eq!(depth, 0);
        assert_eq!(l2.trim(), "by trivial");
    }

    #[test]
    fn test_parse_import_unicode() {
        let mods = parse_import_line("public import Lib.Foo₂'   Bar.Baz").unwrap();
        assert_eq!(mods, vec!["Lib.Foo₂'", "Bar.Baz"]);
    }

    #[test]
    fn test_rh_audit_on_temp_repo() {
        let base = std::env::temp_dir().join("sbir_rh_audit_unit_test");
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("src")).unwrap();
        fs::create_dir_all(base.join(".lake")).unwrap();
        fs::write(base.join("lakefile.toml"), "srcDir = \"src\"\n").unwrap();
        fs::write(
            base.join("src/Main.lean"),
            "import Helper₂\ntheorem main_thm : True := helper_thm\n",
        )
        .unwrap();
        fs::write(
            base.join("src/Helper₂.lean"),
            "theorem helper_thm : True := trivial\ntheorem dup_thm : True := trivial\n",
        )
        .unwrap();
        fs::write(
            base.join("src/DeadFile.lean"),
            "theorem dead_one : True := trivial\n",
        )
        .unwrap();
        fs::write(
            base.join(".lake/Ignored.lean"),
            "theorem ignored : True := trivial\n",
        )
        .unwrap();

        let out_json = base.join("audit.json");
        let args = vec![
            base.to_string_lossy().to_string(),
            "--out-json".to_string(),
            out_json.to_string_lossy().to_string(),
        ];
        let code = run_rh_audit_cli(&args);
        assert_eq!(code, 0);
        let json_str = fs::read_to_string(&out_json).unwrap();
        assert!(json_str.contains("\"total_files\": 3"));
        assert!(json_str.contains("\"reachable_files\": 2"));
        assert!(json_str.contains("\"unreachable_dead_files\": 1"));
        let _ = fs::remove_dir_all(&base);
    }
}
