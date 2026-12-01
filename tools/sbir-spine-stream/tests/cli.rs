#![forbid(unsafe_code)]
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};
static N: AtomicUsize = AtomicUsize::new(0);
struct Dir(PathBuf);
impl Dir {
    fn new() -> Self {
        let p = std::env::temp_dir().join(format!(
            "sbir-cli-test-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&p).unwrap();
        Self(p)
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap()
    }
}
fn run(dir: &Path, args: &[&str], input: &str) -> Output {
    let mut c = Command::new(env!("CARGO_BIN_EXE_sbir-spine-stream"))
        .current_dir(dir)
        .args(["--mem-budget-mb", "32", "--temp-dir", "."])
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    c.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    c.wait_with_output().unwrap()
}
fn ok(o: Output) -> Output {
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    o
}
// Sparse IDs, escaped Unicode name, universe alpha-renaming and different
// proof terms. The kernel test on the real export is recorded separately.
const T: &str = r#"{"meta":{}}
{"in":4,"str":{"pre":0,"str":"\u03b1"}}
{"in":8,"str":{"pre":0,"str":"v"}}
{"in":12,"str":{"pre":0,"str":"first"}}
{"in":16,"str":{"pre":0,"str":"second"}}
{"in":20,"str":{"pre":0,"str":"target"}}
{"il":3,"param":4}
{"il":7,"param":8}
{"ie":10,"sort":3}
{"ie":20,"sort":7}
{"ie":40,"bvar":0}
{"thm":{"name":12,"levelParams":[4],"type":10,"value":40}}
{"thm":{"name":16,"levelParams":[8],"type":20,"value":20}}
{"ie":50,"const":{"name":16,"us":[0]}}
{"def":{"name":20,"levelParams":[],"type":50,"value":50,"hints":"abbrev","safety":"safe"}}
"#;
#[test]
fn rooted_dedup_and_binary_roundtrip() {
    let d = Dir::new();
    fs::write(d.0.join("roots"), "target\n").unwrap();
    let o = ok(run(
        &d.0,
        &["-", "--roots", "roots", "--emit-sbirpack", "out.pack"],
        T,
    ));
    let s = std::str::from_utf8(&o.stdout).unwrap();
    assert!(s.contains("first") && s.contains("target") && !s.contains("second"));
    assert_eq!(s.matches("\"thm\"").count(), 1);
    let decoded = ok(run(&d.0, &["--unpack", "out.pack"], ""));
    assert_eq!(o.stdout, decoded.stdout);
    assert_eq!(fs::metadata(d.0.join("out.pack")).unwrap().len() % 16, 0)
}
#[test]
fn challenge_uses_names_and_fails_closed_on_missing_root() {
    let d = Dir::new();
    let file = d.0.join("challenge");
    let c="{\"meta\":{}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"second\"}}\n{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":99}}\n";
    fs::write(&file, c).unwrap();
    let o = ok(run(&d.0, &["-", "--challenge", "challenge"], T));
    let s = std::str::from_utf8(&o.stdout).unwrap();
    assert!(s.contains("second") && !s.contains("first") && !s.contains("target"));
    fs::write(&file, c.replace("second", "absent")).unwrap();
    assert!(
        !run(&d.0, &["-", "--challenge", "challenge", "-o", "out"], T)
            .status
            .success()
    );
    assert!(!d.0.join("out").exists())
}
#[test]
fn rejects_bad_reference_and_keeps_existing_output() {
    let d = Dir::new();
    assert!(!run(
        &d.0,
        &["-", "-o", "out"],
        "{\"meta\":{}}\n{\"ie\":9,\"app\":{\"fn\":0,\"arg\":0}}\n"
    )
    .status
    .success());
    fs::write(d.0.join("out"), "original").unwrap();
    assert!(!run(&d.0, &["-", "-o", "out"], T).status.success());
    assert_eq!(fs::read(d.0.join("out")).unwrap(), b"original");
    assert_eq!(fs::read_dir(&d.0).unwrap().count(), 1)
}
#[test]
fn closed_and_identity_redexes_reduce_without_capture() {
    let d = Dir::new();
    let s = r#"{"meta":{}}
{"in":1,"str":{"pre":0,"str":"result"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"lam":{"type":0,"body":1,"name":0,"binderInfo":"default"}}
{"ie":3,"app":{"fn":2,"arg":0}}
{"ie":4,"letE":{"type":0,"value":3,"body":1,"name":0,"nondep":false}}
{"axiom":{"name":1,"type":4,"levelParams":[],"isUnsafe":false}}
"#;
    let o = ok(run(&d.0, &["-"], s));
    let log = String::from_utf8(o.stderr).unwrap();
    assert!(log.contains("\"beta\":1,\"zeta\":1"));
    assert!(!String::from_utf8(o.stdout).unwrap().contains("\"bvar\""))
}
#[test]
fn bounded_scan_performs_fingerprinting() {
    let d = Dir::new();
    let o = ok(run(&d.0, &["-", "--scan-lines", "14"], T));
    assert!(o.stdout.is_empty());
    assert!(String::from_utf8(o.stderr)
        .unwrap()
        .contains("\"merged_thms\":1"));
    assert_eq!(fs::read_dir(&d.0).unwrap().count(), 0)
}

#[test]
fn exact_definition_keys_and_universe_positions() {
    let dir = Dir::new();
    let extra = r#"{"in":21,"str":{"pre":0,"str":"copy"}}
{"in":22,"str":{"pre":0,"str":"different"}}
{"in":23,"str":{"pre":0,"str":"left"}}
{"in":24,"str":{"pre":0,"str":"right"}}
{"def":{"name":21,"levelParams":[],"type":50,"value":50,"hints":"abbrev","safety":"safe"}}
{"def":{"name":22,"levelParams":[],"type":50,"value":40,"hints":"abbrev","safety":"safe"}}
{"thm":{"name":23,"levelParams":[4,8],"type":10,"value":40}}
{"thm":{"name":24,"levelParams":[8,4],"type":10,"value":40}}
"#;
    let output = ok(run(&dir.0, &["-"], &format!("{T}{extra}")));
    let s = String::from_utf8(output.stdout).unwrap();
    assert!(!s.contains("copy"));
    assert!(["different", "left", "right"].iter().all(|n| s.contains(n)));
}

#[test]
fn eq_reductions_require_saturated_spines() {
    let dir = Dir::new();
    let mut src = String::from("{\"meta\":{}}\n");
    for (id, parent, name) in [
        (1, 0, "Eq"),
        (2, 1, "refl"),
        (3, 1, "symm"),
        (4, 1, "trans"),
        (5, 0, "target"),
    ] {
        src += &format!("{{\"in\":{id},\"str\":{{\"pre\":{parent},\"str\":\"{name}\"}}}}\n");
    }
    src += "{\"ie\":0,\"sort\":0}\n";
    for id in 1..=3 {
        src += &format!(
            "{{\"ie\":{id},\"const\":{{\"name\":{},\"us\":[]}}}}\n",
            id + 1
        );
    }
    let mut next = 4;
    let mut apply = |mut f, args: &[u32]| {
        for &a in args {
            src += &format!("{{\"ie\":{next},\"app\":{{\"fn\":{f},\"arg\":{a}}}}}\n");
            f = next;
            next += 1;
        }
        f
    };
    let refl = apply(1, &[0, 0]);
    let symm = apply(2, &[0, 0, 0, refl]);
    let trans = apply(3, &[0, 0, 0, 0, symm, refl]);
    src += &format!(
        "{{\"axiom\":{{\"name\":5,\"type\":{trans},\"levelParams\":[],\"isUnsafe\":false}}}}\n"
    );
    let o = ok(run(&dir.0, &["-"], &src));
    let log = String::from_utf8(o.stderr).unwrap();
    assert!(log.contains("\"eq_symm\":1,\"eq_trans\":1"));
}

#[test]
fn pack_preserves_long_unicode_and_literal_bodies() {
    let dir = Dir::new();
    let fixture = r#"{"meta":{}}
{"in":8,"str":{"pre":0,"str":"\uD83D\uDCBE"}}
{"ie":1,"strVal":"a long string with \"escaping\", tabs\t and a newline\n"}
{"ie":3,"natVal":"1234567890123456789012345678901234567890"}
{"ie":4,"const":{"name":8,"us":[0,0,0]}}
{"ie":7,"app":{"fn":4,"arg":3}}
{"def":{"name":8,"type":1,"value":7,"levelParams":[],"safety":"safe","hints":"abbrev"}}
"#;
    let out = ok(run(&dir.0, &["-", "--emit-sbirpack", "pack"], fixture));
    assert_eq!(
        out.stdout,
        ok(run(&dir.0, &["--unpack", "pack"], "")).stdout
    );
    let mut pack = fs::read(dir.0.join("pack")).unwrap();
    pack.pop();
    fs::write(dir.0.join("broken"), pack).unwrap();
    assert!(!run(&dir.0, &["--unpack", "broken", "-o", "out"], "")
        .status
        .success());
    assert!(!dir.0.join("out").exists());
}

#[test]
fn native_nat_op_keeps_implicit_checker_name() {
    let dir = Dir::new();
    fs::write(dir.0.join("roots"), "Nat.shiftRight\n").unwrap();
    let src = r#"{"meta":{}}
{"in":1,"str":{"pre":0,"str":"alias"}}
{"in":2,"str":{"pre":0,"str":"Nat"}}
{"in":3,"str":{"pre":2,"str":"shiftRight"}}
{"in":4,"str":{"pre":0,"str":"instOfNatNat"}}
{"ie":0,"sort":0}
{"thm":{"name":1,"type":0,"value":0,"levelParams":[]}}
{"thm":{"name":4,"type":0,"value":0,"levelParams":[]}}
{"def":{"name":3,"type":0,"value":0,"levelParams":[],"safety":"safe","hints":"abbrev"}}
"#;
    let output = ok(run(&dir.0, &["-", "--roots", "roots"], src));
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("instOfNatNat"));
    assert!(!text.contains("alias"));
}

#[test]
fn chunk_boundary_compaction_is_byte_identical_and_reclaims_dead_nodes() {
    let d1 = Dir::new();
    let d2 = Dir::new();
    fs::write(d1.0.join("roots"), "target\n").unwrap();
    fs::write(d2.0.join("roots"), "target\n").unwrap();

    // Baseline without boundary compaction
    let base = ok(run(
        &d1.0,
        &["-", "--roots", "roots", "--emit-sbirpack", "out.pack"],
        T,
    ));
    // With aggressive chunk-boundary compaction every 4 lines
    let comp = ok(run(
        &d2.0,
        &[
            "-",
            "--roots",
            "roots",
            "--compact-every",
            "4",
            "--emit-sbirpack",
            "out.pack",
        ],
        T,
    ));

    // Output NDJSON and binary .sbirpack must be byte-for-byte identical!
    assert_eq!(base.stdout, comp.stdout);
    assert_eq!(
        fs::read(d1.0.join("out.pack")).unwrap(),
        fs::read(d2.0.join("out.pack")).unwrap()
    );

    // Compaction must have run and reclaimed dead scope/aliased nodes.
    let log = String::from_utf8(comp.stderr).unwrap();
    assert!(
        log.contains("\"compactions\":3"),
        "expected 3 compactions on 15-line input with --compact-every 4, got: {log}"
    );
    assert!(
        !log.contains("\"reclaimed_nodes\":0"),
        "expected reclaimed_nodes > 0 after boundary compaction, got: {log}"
    );
}
