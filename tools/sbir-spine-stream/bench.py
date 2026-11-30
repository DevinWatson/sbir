"""Windows benchmark harness. psutil is used only by this observer."""
import argparse
import ctypes
from ctypes import wintypes
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time
import psutil


def peak_working_set(handle):
    # The process handle remains valid after wait(), including very short runs.
    class Counters(ctypes.Structure):
        _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
            (key, ctypes.c_size_t) for key in ("peak", "rss", "pp", "p", "np", "n", "pf", "ppf")]
    counters = Counters()
    counters.cb = ctypes.sizeof(counters)
    ok = ctypes.windll.psapi.GetProcessMemoryInfo(wintypes.HANDLE(handle),
                                                   ctypes.byref(counters), counters.cb)
    return counters.peak if ok else 0


def measured(argv, require_success=True):
    sample_ns = 200_000_000
    with tempfile.TemporaryFile() as log:
        start = time.perf_counter_ns()
        p = subprocess.Popen([str(x) for x in argv], stdout=log, stderr=log)
        parent = psutil.Process(p.pid)
        peaks = [0, 0, 0]
        samples = []
        while p.poll() is None:
            try:
                info = parent.memory_info()
                kids = parent.children(recursive=True)
                child_rss = child_peak = 0
                for kid in kids:
                    try:
                        m = kid.memory_info()
                        child_rss += m.rss
                        child_peak += m.peak_wset
                    except psutil.NoSuchProcess:
                        pass
                peaks = list(map(max, peaks, [info.peak_wset, child_peak, info.rss + child_rss]))
                samples.append((time.perf_counter_ns() - start, info.rss, child_rss))
            except psutil.NoSuchProcess:
                pass
            try:
                p.wait(timeout=sample_ns / 10**9)
            except subprocess.TimeoutExpired:
                pass
        elapsed = time.perf_counter_ns() - start
        peaks[0] = max(peaks[0], peak_working_set(int(p._handle)))
        end_scan = [r for t, r, child in samples if child and t >= elapsed * 3 // 4]
        tail = sorted(end_scan)
        log.seek(0)
        lines = log.read().decode("utf-8", "replace").splitlines()
        stats = next((json.loads(x) for x in reversed(lines) if x.startswith("{")), {})
        if require_success and p.returncode:
            raise RuntimeError(f"{argv} exited {p.returncode}: {lines[-15:]}")
        print(f"{Path(argv[0]).name} exited {p.returncode} in {elapsed // 10**6} ms", flush=True)
        return dict(exit_code=p.returncode, wall_ns=elapsed, peak_rss_bytes=peaks[0],
                    peak_rss_mb=peaks[0] / 2**20, wall_s=elapsed / 10**9,
                    decoder_peak_rss_bytes=peaks[1], sampled_tree_peak_rss_bytes=peaks[2],
                    tail_samples_ns_parent_child_bytes=samples[-6:], stats=stats,
                    final_quarter_scan_parent_rss_bytes=(
                        dict(min=tail[0], median=tail[len(tail)//2], max=tail[-1],
                             samples=len(tail)) if tail else None),
                    log_tail=lines[-5:])


def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    p = argparse.ArgumentParser()
    for arg in ("exe", "input", "output", "scratch"):
        p.add_argument("--" + arg, type=Path, required=True)
    p.add_argument("--checker", type=Path)
    p.add_argument("--roots", type=Path)
    p.add_argument("--record-rejection", action="store_true")
    p.add_argument("--prefix", type=int)
    args = p.parse_args()
    args.scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.scratch) as d:
        nd, pack = (Path(d) / x for x in ("out.ndjson", "out.sbirpack"))
        mb = 1280 if args.prefix else 512
        cmd = [args.exe, args.input, "--temp-dir", d, "--mem-budget-mb", mb]
        if args.prefix:
            cmd += ["--scan-lines", args.prefix]
        else:
            cmd += ["-o", nd, "--emit-sbirpack", pack]
        if args.roots:
            cmd += ["--roots", args.roots]
        result = measured(cmd)
        result.update(input=str(args.input.resolve()), mem_budget_mb=mb,
                      source_file_bytes=args.input.stat().st_size)
        if args.prefix:
            st = result["stats"]
            result.update(lines_per_s=st["lines"] * 10**9 / result["wall_ns"],
                          mib_per_s=st["input_bytes"] * 10**9 / (2**20 * result["wall_ns"]))
        else:
            if args.roots:
                result["roots"] = args.roots.read_text().splitlines()
            result.update(ndjson_bytes=nd.stat().st_size, sbirpack_bytes=pack.stat().st_size,
                          ndjson_sha256=digest(nd), sbirpack_sha256=digest(pack),
                          input_sha256=digest(args.input))
            result["checker"] = measured([args.checker, "--verified", nd], not args.record_rejection)
            unpacked = Path(d) / "unpacked.ndjson"
            measured([args.exe, "--unpack", pack, "-o", unpacked])
            if digest(unpacked) != result["ndjson_sha256"]:
                raise RuntimeError("archive round trip differs")
            result["pack_roundtrip_sha256_match"] = True
        args.output.write_text(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

