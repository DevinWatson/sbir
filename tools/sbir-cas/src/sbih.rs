//! Structural Interface Hashing (`.sbih`) Early-Cutoff Extractor for Lean 4.
//!
//! Produces two deterministic SHA-256 digests from a `.lean` source file:
//! - `full_hash`: SHA-256 of `\n`-normalized source bytes.
//! - `sbih_hash`: SHA-256 of the public structural interface ONLY
//!   (imports, namespaces, sections, attributes `@[...]`, `def`/`abbrev`/
//!   `inductive`/`structure`/`class`/`instance`/`axiom`/`opaque`, and ONLY
//!   the type signatures of `theorem`/`lemma` declarations — stripping
//!   `:= by ...`, `:= ...`, `where ...`, and pattern-matching proof bodies).

use sbir_format::sha256::Sha256;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SbihResult {
    pub full_hash: String,
    pub sbih_hash: String,
    pub interface_tokens: usize,
    pub stripped_theorems: usize,
    pub normalized_interface: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Token {
    text: String,
    col: usize,
    kind: TokKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Ident,
    String,
    Char,
    OpenDelim,
    CloseDelim,
    AttrStart, // "@["
    Assign,    // ":="
    Colon,     // ":"
    Pipe,      // "|"
    Semi,      // ";"
    Other,
}

pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finalize()
}

pub fn to_hex(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub fn from_hex(s: &str) -> Result<[u8; 32], String> {
    let s = s.trim();
    if s.len() != 64 {
        return Err(format!("expected 64-char hex digest, got {} chars", s.len()));
    }
    let mut out = [0u8; 32];
    let bytes = s.as_bytes();
    for i in 0..32 {
        let hi = hex_nibble(bytes[2 * i])?;
        let lo = hex_nibble(bytes[2 * i + 1])?;
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex byte: 0x{:02x}", b)),
    }
}

pub fn normalize_newlines(src: &str) -> String {
    if !src.contains('\r') {
        return src.to_string();
    }
    let mut out = String::with_capacity(src.len());
    let mut chars = src.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\r' {
            if chars.peek() == Some(&'\n') {
                let _ = chars.next();
            }
            out.push('\n');
        } else {
            out.push(c);
        }
    }
    out
}

fn tokenize_lean(src: &str) -> Vec<Token> {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut i = 0;
    let mut col = 0;
    let mut tokens = Vec::new();

    while i < n {
        let c = chars[i];

        // Whitespace
        if c == '\n' {
            i += 1;
            col = 0;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            col += 1;
            continue;
        }

        // Line comment: -- ...
        if c == '-' && i + 1 < n && chars[i + 1] == '-' {
            i += 2;
            col += 2;
            while i < n && chars[i] != '\n' {
                i += 1;
                col += 1;
            }
            continue;
        }

        // Nested block comment: /- ... -/
        if c == '/' && i + 1 < n && chars[i + 1] == '-' {
            let mut depth = 1usize;
            i += 2;
            col += 2;
            while i < n && depth > 0 {
                if chars[i] == '\n' {
                    i += 1;
                    col = 0;
                } else if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                    col += 2;
                } else if chars[i] == '-' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                    col += 2;
                } else {
                    i += 1;
                    col += 1;
                }
            }
            continue;
        }

        let start_col = col;

        // String literal
        if c == '"' {
            let mut s = String::new();
            s.push(c);
            i += 1;
            col += 1;
            while i < n {
                let ch = chars[i];
                s.push(ch);
                i += 1;
                if ch == '\n' {
                    col = 0;
                } else {
                    col += 1;
                }
                if ch == '\\' && i < n {
                    let esc = chars[i];
                    s.push(esc);
                    i += 1;
                    if esc == '\n' {
                        col = 0;
                    } else {
                        col += 1;
                    }
                } else if ch == '"' {
                    break;
                }
            }
            tokens.push(Token {
                text: s,
                col: start_col,
                kind: TokKind::String,
            });
            continue;
        }

        // Char literal (only if closed within a few chars, else prime ' in identifier/type)
        if c == '\'' && i + 1 < n {
            if chars[i + 1] == '\\' && i + 3 < n && chars[i + 3] == '\'' {
                let s: String = chars[i..=i + 3].iter().collect();
                i += 4;
                col += 4;
                tokens.push(Token {
                    text: s,
                    col: start_col,
                    kind: TokKind::Char,
                });
                continue;
            } else if chars[i + 1] != '\'' && i + 2 < n && chars[i + 2] == '\'' {
                let s: String = chars[i..=i + 2].iter().collect();
                i += 3;
                col += 3;
                tokens.push(Token {
                    text: s,
                    col: start_col,
                    kind: TokKind::Char,
                });
                continue;
            }
        }

        // Guillemet identifier «...»
        if c == '«' {
            let mut s = String::new();
            s.push(c);
            i += 1;
            col += 1;
            while i < n {
                let ch = chars[i];
                s.push(ch);
                i += 1;
                if ch == '\n' {
                    col = 0;
                } else {
                    col += 1;
                }
                if ch == '»' {
                    break;
                }
            }
            tokens.push(Token {
                text: s,
                col: start_col,
                kind: TokKind::Ident,
            });
            continue;
        }

        // Attribute start @[
        if c == '@' && i + 1 < n && chars[i + 1] == '[' {
            i += 2;
            col += 2;
            tokens.push(Token {
                text: "@[".to_string(),
                col: start_col,
                kind: TokKind::AttrStart,
            });
            continue;
        }

        // Assign :=
        if c == ':' && i + 1 < n && chars[i + 1] == '=' {
            i += 2;
            col += 2;
            tokens.push(Token {
                text: ":=".to_string(),
                col: start_col,
                kind: TokKind::Assign,
            });
            continue;
        }

        // Single delimiters (emit each `{` and `}` individually so `}}` balances `{{` / `{ ... { ... } }`)
        match c {
            '(' | '{' | '[' => {
                i += 1;
                col += 1;
                tokens.push(Token {
                    text: c.to_string(),
                    col: start_col,
                    kind: TokKind::OpenDelim,
                });
                continue;
            }
            ')' | '}' | ']' => {
                i += 1;
                col += 1;
                tokens.push(Token {
                    text: c.to_string(),
                    col: start_col,
                    kind: TokKind::CloseDelim,
                });
                continue;
            }
            ':' => {
                i += 1;
                col += 1;
                tokens.push(Token {
                    text: ":".to_string(),
                    col: start_col,
                    kind: TokKind::Colon,
                });
                continue;
            }
            '|' => {
                i += 1;
                col += 1;
                tokens.push(Token {
                    text: "|".to_string(),
                    col: start_col,
                    kind: TokKind::Pipe,
                });
                continue;
            }
            ';' => {
                i += 1;
                col += 1;
                tokens.push(Token {
                    text: ";".to_string(),
                    col: start_col,
                    kind: TokKind::Semi,
                });
                continue;
            }
            _ => {}
        }

        // Hash-prefixed commands (#check, #eval, #print, #reduce, etc.) or bare `#`
        if c == '#' {
            let mut s = String::from('#');
            i += 1;
            col += 1;
            while i < n && is_ident_continue(chars[i]) {
                s.push(chars[i]);
                i += 1;
                col += 1;
            }
            tokens.push(Token {
                text: s,
                col: start_col,
                kind: TokKind::Ident,
            });
            continue;
        }

        // Identifier / keyword / number
        if is_ident_start(c) || c.is_ascii_digit() {
            let mut s = String::new();
            while i < n && is_ident_continue(chars[i]) {
                s.push(chars[i]);
                i += 1;
                col += 1;
            }
            tokens.push(Token {
                text: s,
                col: start_col,
                kind: TokKind::Ident,
            });
            continue;
        }

        // Other operator/symbol (consume multi-char ASCII operators like =>, ->, etc.)
        if is_op_char(c) {
            let mut s = String::new();
            while i < n && is_op_char(chars[i]) {
                // Stop before comment or @[ or :=
                if chars[i] == '-' && i + 1 < n && chars[i + 1] == '-' {
                    break;
                }
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
                    break;
                }
                s.push(chars[i]);
                i += 1;
                col += 1;
            }
            tokens.push(Token {
                text: s,
                col: start_col,
                kind: TokKind::Other,
            });
            continue;
        }

        // Fallback single char
        i += 1;
        col += 1;
        tokens.push(Token {
            text: c.to_string(),
            col: start_col,
            kind: TokKind::Other,
        });
    }

    tokens
}

fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

fn is_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\'' || c == '.' || c == '?' || c == '!'
}

fn is_op_char(c: char) -> bool {
    matches!(
        c,
        '=' | '<' | '>' | '+' | '-' | '*' | '/' | '^' | '&' | '!' | '?' | '~' | '%' | '$' | '\\'
    )
}

fn is_decl_modifier(s: &str) -> bool {
    matches!(
        s,
        "private"
            | "protected"
            | "public"
            | "meta"
            | "noncomputable"
            | "unsafe"
            | "partial"
            | "scoped"
            | "local"
    )
}

fn is_command_keyword(s: &str) -> bool {
    matches!(
        s,
        "import"
            | "module"
            | "prelude"
            | "namespace"
            | "section"
            | "end"
            | "open"
            | "export"
            | "include"
            | "omit"
            | "universe"
            | "universes"
            | "variable"
            | "variables"
            | "set_option"
            | "attribute"
            | "theorem"
            | "lemma"
            | "def"
            | "abbrev"
            | "irreducible_def"
            | "inductive"
            | "coinductive"
            | "structure"
            | "class"
            | "instance"
            | "axiom"
            | "opaque"
            | "example"
            | "mutual"
            | "deriving"
            | "seal"
            | "alias"
            | "run_cmd"
            | "notation"
            | "infix"
            | "infixl"
            | "infixr"
            | "prefix"
            | "postfix"
            | "macro"
            | "macro_rules"
            | "syntax"
            | "elab"
            | "elab_rules"
            | "declare_syntax_cat"
            | "initialize"
            | "builtin_initialize"
            | "#check"
            | "#eval"
            | "#print"
            | "#reduce"
    )
}

fn starts_new_command(tok: &Token) -> bool {
    tok.kind == TokKind::AttrStart
        || (tok.kind == TokKind::Ident
            && (is_decl_modifier(&tok.text) || is_command_keyword(&tok.text)))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    Normal,
    InTheoremSig {
        decl_col: usize,
        saw_type_colon: bool,
        in_let_bind: bool,
        in_match: bool,
    },
    SkippingProof {
        decl_col: usize,
    },
}

/// Extract structural interface and compute `(full_hash, sbih_hash)` for a Lean 4 source.
pub fn hash_lean_source(src: &str) -> SbihResult {
    let normalized_src = normalize_newlines(src);
    let full_digest = sha256_bytes(normalized_src.as_bytes());
    let full_hash = to_hex(&full_digest);

    let tokens = tokenize_lean(&normalized_src);
    let mut out_tokens: Vec<&str> = Vec::with_capacity(tokens.len());
    let mut stripped_theorems = 0usize;

    let mut mode = Mode::Normal;
    let mut depth = 0usize;
    // Track the column of the start of the current declaration header
    // (e.g. `@[` or `private` / `noncomputable` before `theorem`/`lemma`).
    let mut pending_decl_col: Option<usize> = None;
    let mut in_attr = false;
    let mut attr_depth = 0usize;

    for tok in &tokens {
        // Check if we are skipping a theorem/lemma proof body
        if let Mode::SkippingProof { decl_col } = mode {
            let is_where_clause = depth == 0 && tok.kind == TokKind::Ident && tok.text == "where";
            if depth == 0 && ((tok.col <= decl_col && starts_new_command(tok)) || is_where_clause) {
                mode = Mode::Normal;
                pending_decl_col = None;
                // Fall through to process this new command or `where` clause
            } else {
                match tok.kind {
                    TokKind::OpenDelim | TokKind::AttrStart => depth += 1,
                    TokKind::CloseDelim => depth = depth.saturating_sub(1),
                    _ => {}
                }
                continue;
            }
        }

        // Track attribute blocks @[ ... ] so modifiers/decl_col stay attached
        if tok.kind == TokKind::AttrStart && depth == 0 && !in_attr {
            if pending_decl_col.is_none() {
                pending_decl_col = Some(tok.col);
            }
            in_attr = true;
            attr_depth = 1;
            depth += 1;
            out_tokens.push(&tok.text);
            continue;
        }

        if in_attr {
            match tok.kind {
                TokKind::OpenDelim | TokKind::AttrStart => {
                    depth += 1;
                    attr_depth += 1;
                }
                TokKind::CloseDelim => {
                    depth = depth.saturating_sub(1);
                    attr_depth = attr_depth.saturating_sub(1);
                    if attr_depth == 0 {
                        in_attr = false;
                    }
                }
                _ => {}
            }
            out_tokens.push(&tok.text);
            continue;
        }

        match mode {
            Mode::Normal => {
                if depth == 0 && tok.kind == TokKind::Ident {
                    if is_decl_modifier(&tok.text) {
                        if pending_decl_col.is_none() {
                            pending_decl_col = Some(tok.col);
                        }
                    } else if tok.text == "theorem" || tok.text == "lemma" {
                        let decl_col = pending_decl_col.unwrap_or(tok.col);
                        pending_decl_col = None;
                        mode = Mode::InTheoremSig {
                            decl_col,
                            saw_type_colon: false,
                            in_let_bind: false,
                            in_match: false,
                        };
                    } else if is_command_keyword(&tok.text) {
                        pending_decl_col = None;
                    }
                } else if depth == 0 {
                    pending_decl_col = None;
                }

                match tok.kind {
                    TokKind::OpenDelim | TokKind::AttrStart => depth += 1,
                    TokKind::CloseDelim => depth = depth.saturating_sub(1),
                    _ => {}
                }
                out_tokens.push(&tok.text);
            }
            Mode::InTheoremSig {
                decl_col,
                mut saw_type_colon,
                mut in_let_bind,
                mut in_match,
            } => {
                // If another top-level command starts before any proof body (e.g. malformed or axiom-like),
                // exit theorem sig mode cleanly.
                if depth == 0 && tok.col <= decl_col && starts_new_command(tok) {
                    mode = Mode::Normal;
                    pending_decl_col = None;
                    if is_decl_modifier(&tok.text) {
                        pending_decl_col = Some(tok.col);
                    } else if tok.text == "theorem" || tok.text == "lemma" {
                        mode = Mode::InTheoremSig {
                            decl_col: tok.col,
                            saw_type_colon: false,
                            in_let_bind: false,
                            in_match: false,
                        };
                    }
                    out_tokens.push(&tok.text);
                    continue;
                }

                if depth == 0 {
                    if tok.kind == TokKind::Colon && !saw_type_colon {
                        saw_type_colon = true;
                        mode = Mode::InTheoremSig {
                            decl_col,
                            saw_type_colon,
                            in_let_bind,
                            in_match,
                        };
                        out_tokens.push(&tok.text);
                        continue;
                    }

                    if saw_type_colon {
                        if tok.kind == TokKind::Ident && tok.text == "let" {
                            in_let_bind = true;
                            mode = Mode::InTheoremSig {
                                decl_col,
                                saw_type_colon,
                                in_let_bind,
                                in_match,
                            };
                            out_tokens.push(&tok.text);
                            continue;
                        }
                        if in_let_bind && (tok.kind == TokKind::Semi || (tok.kind == TokKind::Ident && tok.text == "in")) {
                            in_let_bind = false;
                            mode = Mode::InTheoremSig {
                                decl_col,
                                saw_type_colon,
                                in_let_bind,
                                in_match,
                            };
                            out_tokens.push(&tok.text);
                            continue;
                        }
                        if tok.kind == TokKind::Ident && tok.text == "match" {
                            in_match = true;
                            mode = Mode::InTheoremSig {
                                decl_col,
                                saw_type_colon,
                                in_let_bind,
                                in_match,
                            };
                            out_tokens.push(&tok.text);
                            continue;
                        }

                        let is_proof_start = (!in_let_bind && tok.kind == TokKind::Assign)
                            || (!in_let_bind && !in_match && tok.kind == TokKind::Pipe);

                        if is_proof_start {
                            stripped_theorems += 1;
                            mode = Mode::SkippingProof { decl_col };
                            out_tokens.push("<PROOF>");
                            continue;
                        }
                    }
                }

                match tok.kind {
                    TokKind::OpenDelim | TokKind::AttrStart => depth += 1,
                    TokKind::CloseDelim => depth = depth.saturating_sub(1),
                    _ => {}
                }
                mode = Mode::InTheoremSig {
                    decl_col,
                    saw_type_colon,
                    in_let_bind,
                    in_match,
                };
                out_tokens.push(&tok.text);
            }
            Mode::SkippingProof { .. } => unreachable!(),
        }
    }

    let normalized_interface = out_tokens.join(" ");
    let mut h = Sha256::new();
    h.update(b"SBIR-SBIH-v1\0");
    h.update(normalized_interface.as_bytes());
    let sbih_hash = to_hex(&h.finalize());

    SbihResult {
        full_hash,
        sbih_hash,
        interface_tokens: out_tokens.len(),
        stripped_theorems,
        normalized_interface,
    }
}
