#![forbid(unsafe_code)]
mod disk;
mod engine;
mod json;
mod model;
mod sha;
mod wire;
use disk::Scratch;
use engine::{Engine, Maps};
use std::{
    env,
    fs::{self, File},
    io::{self, BufRead, BufReader, BufWriter, Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    time::Instant,
};
type R<T> = io::Result<T>;
fn bad(s: impl std::fmt::Display) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, s.to_string())
}
const HELP:&str="sbir-spine-stream INPUT [-o FILE] [--emit-sbirpack FILE] [--roots FILE] [--challenge FILE] [--compact-every N] [--mem-budget-mb 4096] [--temp-dir DIR]\nsbir-spine-stream INPUT --scan-lines N [--compact-every N] [--mem-budget-mb MB]\nsbir-spine-stream --unpack PACK [-o FILE]\nUse - for standard input/output. Root files contain one dotted declaration name per line. Outputs must be new files.";
struct Options {
    input: String,
    output: String,
    archive: Option<PathBuf>,
    unpack: bool,
    roots: Option<String>,
    challenge: Option<String>,
    prefix: Option<u64>,
    compact_every: u64,
    mb: usize,
    temp: PathBuf,
}
impl Options {
    fn parse() -> R<Self> {
        let mut a = env::args().skip(1);
        let mut opt = Self {
            input: String::new(),
            output: "-".into(),
            archive: None,
            unpack: false,
            roots: None,
            challenge: None,
            prefix: None,
            compact_every: 0,
            mb: 4096,
            temp: env::temp_dir(),
        };
        while let Some(k) = a.next() {
            let mut val = || {
                a.next()
                    .ok_or_else(|| bad(format!("missing argument for {k}")))
            };
            match k.as_str() {
                "--input" => opt.input = val()?,
                "-o" | "--output" => opt.output = val()?,
                "--unpack" => {
                    opt.input = val()?;
                    opt.unpack = true
                }
                "--roots" => opt.roots = Some(val()?),
                "--challenge" => opt.challenge = Some(val()?),
                "--scan-lines" => opt.prefix = Some(val()?.parse().map_err(bad)?),
                "--compact-every" => opt.compact_every = val()?.parse().map_err(bad)?,
                "--emit-sbirpack" => opt.archive = Some(val()?.into()),
                "--temp-dir" => opt.temp = val()?.into(),
                "--mem-budget-mb" => opt.mb = val()?.parse().map_err(bad)?,
                "--help" | "-h" => {
                    println!("{HELP}");
                    std::process::exit(0)
                }
                "-" if opt.input.is_empty() => opt.input = k,
                _ if !k.starts_with('-') && opt.input.is_empty() => opt.input = k,
                _ => return Err(bad(format!("unexpected argument {k}"))),
            }
        }
        if opt.input.is_empty() || !(32..=16384).contains(&opt.mb) || opt.prefix == Some(0) {
            return Err(bad(HELP));
        }
        if opt.prefix.is_some()
            && (opt.output != "-"
                || opt.archive.is_some()
                || opt.challenge.is_some()
                || opt.roots.is_some()
                || opt.unpack)
        {
            return Err(bad("scan mode takes only one input and no output"));
        }
        if opt.unpack && (opt.archive.is_some() || opt.challenge.is_some() || opt.roots.is_some()) {
            return Err(bad("invalid unpack options"));
        }
        Ok(opt)
    }
}

// Reserve decoder memory before sizing any Rust caches or line buffers.
fn decoder_window(mb: usize) -> R<usize> {
    if mb < 128 {
        return Err(bad("compressed input requires at least 128 MiB"));
    }
    Ok(1usize << (mb - 96).min(1024).ilog2())
}
struct Input {
    r: Box<dyn Read>,
    child: Option<Child>,
}
impl Input {
    fn open(s: &str, mb: usize) -> R<Self> {
        if s == "-" {
            return Ok(Self {
                r: Box::new(io::stdin()),
                child: None,
            });
        }
        if !s.ends_with(".zst") {
            return Ok(Self {
                r: Box::new(File::open(s)?),
                child: None,
            });
        }
        let window = decoder_window(mb)?;
        let log = 20 + window.ilog2();
        let z = Command::new("zstd")
            .args([
                "-q",
                "-d",
                "-c",
                &format!("-M{}MB", 1usize << (log - 20)),
                "--",
                s,
            ])
            .stdout(Stdio::piped())
            .spawn();
        let mut child = match z {
            Ok(c) => c,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                let code="import sys,shutil\nfrom compression import zstd\nwith zstd.open(sys.argv[1],options={zstd.DecompressionParameter.window_log_max:int(sys.argv[2])}) as src: shutil.copyfileobj(src,sys.stdout.buffer,262144)";
                Command::new("python")
                    .args(["-c", code, s, &log.to_string()])
                    .stdout(Stdio::piped())
                    .spawn()?
            }
            Err(e) => return Err(e),
        };
        eprintln!("decoder_pid={}", child.id());
        let r = Box::new(child.stdout.take().unwrap());
        Ok(Self {
            r,
            child: Some(child),
        })
    }
    fn finish(&mut self, prefix: bool) -> R<()> {
        if let Some(mut c) = self.child.take() {
            if prefix {
                let _ = c.kill();
            }
            let s = c.wait()?;
            if !prefix && !s.success() {
                return Err(bad(format!("zstd decoder exited {s}")));
            }
        }
        Ok(())
    }
}
impl Drop for Input {
    fn drop(&mut self) {
        if let Some(c) = &mut self.child {
            let _ = c.kill();
            let _ = c.wait();
        }
    }
}
fn bounded_line(r: &mut impl BufRead, b: &mut Vec<u8>, cap: usize) -> R<usize> {
    b.clear();
    loop {
        let chunk = r.fill_buf()?;
        if chunk.is_empty() {
            break;
        }
        let end = chunk.iter().position(|&c| c == b'\n');
        let n = end.map_or(chunk.len(), |i| i + 1);
        if n > cap - b.len() {
            return Err(bad("record exceeds configured byte budget"));
        }
        b.extend_from_slice(&chunk[..n]);
        r.consume(n);
        if end.is_some() {
            break;
        }
    }
    Ok(b.len())
}
fn scan(e: &mut Engine, m: &mut Maps, s: &str, o: &Options, pins: bool) -> R<()> {
    let mut input = Input::open(s, o.mb)?;
    let mut buf = vec![];
    let mut r = BufReader::with_capacity(262144, &mut input.r);
    let mut lines = 0u64;
    let cap = e.tokens * 32;
    while pins || Some(lines) != o.prefix {
        let n = bounded_line(&mut r, &mut buf, cap)?;
        if n == 0 {
            break;
        }
        lines += 1;
        let parsed = json::parse(&buf, e.tokens).and_then(|j| {
            if lines == 1 && j.field("meta").is_err() {
                return Err(bad("first row must be export header"));
            }
            e.ingest(j, m, pins)
        });
        parsed.map_err(|err| bad(format!("{s} line {lines}: {err}")))?;
        if !pins {
            e.stats.lines += 1;
            e.stats.bytes += n as u64;
            if o.compact_every != 0 && lines % o.compact_every == 0 {
                e.compact_boundary(m)?;
            }
            if lines % 1_000_000 == 0 {
                eprintln!("scan_lines={lines}")
            }
        }
    }
    input.finish(!pins && Some(lines) == o.prefix)?;
    if !pins && o.prefix.is_some_and(|n| lines < n) {
        return Err(bad("input ended before requested prefix"));
    }
    Ok(())
}

/// Stage each file beside its destination. Atomic no-clobber publication
/// also prevents input/output aliases from truncating an export.
struct Output {
    w: BufWriter<Box<dyn Write>>,
    paths: Option<(PathBuf, PathBuf)>,
}
impl Output {
    fn new(dest: &str) -> R<Self> {
        if dest == "-" {
            return Ok(Self {
                w: BufWriter::new(Box::new(io::stdout())),
                paths: None,
            });
        }
        let p = Path::new(dest);
        if p.try_exists()? {
            return Err(bad(format!("output exists: {dest}")));
        }
        let mut tmp = p.as_os_str().to_owned();
        tmp.push(format!(".{}.partial", std::process::id()));
        let tmp = PathBuf::from(tmp);
        let f = File::create_new(&tmp)?;
        Ok(Self {
            w: BufWriter::with_capacity(262144, Box::new(f)),
            paths: Some((tmp, p.into())),
        })
    }
    fn publish(&mut self) -> R<()> {
        self.w.flush()?;
        if let Some((tmp, dst)) = &self.paths {
            fs::hard_link(tmp, dst)?
        }
        Ok(())
    }
}
impl Drop for Output {
    fn drop(&mut self) {
        if let Some((tmp, _)) = &self.paths {
            let _ = fs::remove_file(tmp);
        }
    }
}
fn run() -> R<()> {
    let o = Options::parse()?;
    let t = Instant::now();
    let compressed =
        o.input.ends_with(".zst") || o.challenge.as_deref().is_some_and(|s| s.ends_with(".zst"));
    let reserve = if compressed {
        decoder_window(o.mb)? + 48
    } else {
        0
    };
    let bytes = (o.mb - reserve) * 1048576;
    if o.unpack {
        let mut i = Input::open(&o.input, o.mb)?;
        let mut out = Output::new(&o.output)?;
        wire::unpack(&mut BufReader::new(&mut i.r), &mut out.w, bytes / 64)?;
        i.finish(false)?;
        return out.publish();
    }
    let scratch = Scratch::new(&o.temp)?;
    let unit = bytes / 80;
    let mut e = Engine::new(&scratch.0, unit, bytes / 4096)?;
    if let Some(file) = &o.roots {
        let mut r = BufReader::new(File::open(file)?);
        let mut b = vec![];
        while bounded_line(&mut r, &mut b, bytes / 128)? != 0 {
            let s = std::str::from_utf8(&b).map_err(bad)?.trim();
            if !s.is_empty() {
                let id = e.path(s)?;
                e.pin(id)?
            }
        }
    }
    if let Some(file) = &o.challenge {
        let mut m = Maps::new(&scratch.0, unit, "challenge")?;
        scan(&mut e, &mut m, file, &o, true)?
    }
    {
        let mut m = Maps::new(&scratch.0, unit, "input")?;
        scan(&mut e, &mut m, &o.input, &o, false)?
    }
    if o.prefix.is_none() {
        eprintln!("marking live cone");
        e.mark(o.challenge.is_some() || o.roots.is_some())?;
        let mut out = Output::new(&o.output)?;
        let mut pack = o
            .archive
            .as_ref()
            .map(|p| Output::new(p.to_str().ok_or_else(|| bad("invalid archive path"))?))
            .transpose()?;
        eprintln!("emitting");
        e.emit(
            &mut out.w,
            pack.as_mut().map(|p| &mut p.w as &mut dyn Write),
            unit * 2,
        )?;
        if let Some(p) = &mut pack {
            p.w.flush()?
        }
        out.w.flush()?;
        if let Some(p) = &mut pack {
            p.publish()?
        }
        if let Err(err) = out.publish() {
            if let Some((_, dst)) = pack.as_ref().and_then(|p| p.paths.as_ref()) {
                let _ = fs::remove_file(dst);
            }
            return Err(err);
        }
    }
    let s = &e.stats;
    eprintln!("{{\"lines\":{},\"input_bytes\":{},\"decls_before\":{},\"exprs_before\":{},\"names_before\":{},\"levels_before\":{},\"decls_after\":{},\"exprs_after\":{},\"names_after\":{},\"levels_after\":{},\"constant_refs\":{},\"merged_thms\":{},\"merged_defs\":{},\"eq_symm\":{},\"eq_trans\":{},\"beta\":{},\"zeta\":{},\"engine_ms\":{},\"compactions\":{},\"reclaimed_nodes\":{}}}",s.lines,s.bytes,s.decls,s.exprs,s.names,s.levels,s.out[3],s.out[2],s.out[0],s.out[1],s.refs,s.merged[0],s.merged[1],s.rewrites[0],s.rewrites[1],s.rewrites[2],s.rewrites[3],t.elapsed().as_millis(),s.compactions,s.reclaimed_nodes);
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("sbir-spine-stream: {e}");
        std::process::exit(1)
    }
}
