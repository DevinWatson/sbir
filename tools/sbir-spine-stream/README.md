# sbir-spine-stream

A standalone, untrusted lean4export 3.x compactor. The Rust crate requires Rust 1.85 or later and only the standard library. The stock kernel remains the verifier. The compactor's exit status reports I/O and transformation success. Run the checker separately for an acceptance verdict.

~~~powershell
$build = Join-Path $env:TEMP 'sbir-spine-stream'
cargo +1.85.0 build --release --offline --target-dir $build
& "$build\release\sbir-spine-stream.exe" input.ndjson --mem-budget-mb 512 -o compact.ndjson --emit-sbirpack compact.pack
& "$build\release\sbir-spine-stream.exe" solution.ndjson.zst --challenge challenge.ndjson --temp-dir D:\scratch -o solution-compact.ndjson
& "$build\release\sbir-spine-stream.exe" solution.ndjson.zst --scan-lines 5000000 --mem-budget-mb 1280
& "$build\release\sbir-spine-stream.exe" --unpack compact.pack -o roundtrip.ndjson
con-ron.exe --verified compact.ndjson
~~~

Use a new path for each output. Omit `-o` for stdout and use input `-` for stdin. A byte-preserving shell pipeline can connect either end to zstd. Direct .zst input uses zstd on PATH, falling back to Python 3.14's standard compression.zstd. End-of-stream decoder errors propagate. Prefix scans deliberately terminate and reap the decoder after the requested number of lines. Diagnostics go to stderr.

`--roots FILE` takes one dotted name per line. Decimal components denote numeric Lean name components. For names with embedded dots or literal decimal strings use `--challenge FILE`, which matches typed, hierarchical names independently of input IDs. The two options take their union. A challenge pins every declaration name, including every member of an inductive block. Missing pins fail the run. With no root list the public surface is all source declarations except eligible duplicates. Explicit roots retain their transitive cone, indivisible inductive blocks, and conservative implicit dependencies for live literals.

## Disk representation and bounds

The scanner reads one bounded JSON line at a time, maps sparse input IDs through three paged tables and writes a DAG of four little-endian u32 words per node. UTF-8 components, literal data and declaration objects occupy a length-prefixed payload file with 64-bit offsets. Universe argument lists are linked rows. Source IDs and internal row IDs must fit u32. An export approaching four billion internal rows requires a different format. Scratch space grows with the input.

Each table uses a fixed number of direct-mapped write-back pages of approximately 16 KiB. Separate disk indexes hold hierarchical name fingerprints, declaration fingerprints, per-name constant-use counts, pins and declaration owners, and per-node mark and renumber data. Each incoming source Const row increments its named declaration's count. Merkle hashing and graph traversal use a paged work stack. A cache collision can cause I/O or miss a sharing opportunity. Window matches compare all four node words.

Theorem keys hash the ordered universe binder count and structural type using SHA-256. Definitions also hash the value and safety field. Local binders use de Bruijn indices and universe parameters use their positions in the declaration. The compactor normalizes display binder names, binder annotations and the let dependency hint. The first eligible declaration in input order is the representative. Pinned names keep their own declarations. Reducibility hints on surviving definitions are preserved. Declaration and name lookup assumes SHA-256 collision resistance inside this untrusted tool.

Reductions run as children become available, before liveness, so discarded proof nodes can disappear. They recognize saturated double symmetry, symmetry of reflexivity and transitivity with reflexivity. Beta and zeta handle a variable body (including decrementing a free index) or a closed constant, sort or literal body. Other redexes retain their original structure. A reverse sweep and disk worklist trace the cone, including forward name-to-declaration edges. Emission renumbers names, levels and expressions and applies a second bounded sharing window. Declarations keep input order. The tool expects a valid export.

Stock con-ron looks up extra names when it checks the eight optimized Nat operations. The included 174-name table records the union of their defining-expression, certificate-proof, and type-pin footprints across the checker's supported toolchains. Those names keep their identities. Tracing a live operation also retains the footprint members already declared at that point. The extractor reads con-ron's generated crates/con-ron-core/src/kernel/pins_text.rs (SHA-256 a641aded4d4219dff800fb06ef729d264a757667e908638cbc7e6414c2956705). No checker code or proof term is linked into the compactor.

The configured budget is in MiB, from 32 to 16,384. For compressed input the process reserves a capped decoder window (at most 1 GiB) and 48 MiB of overhead before sizing its own storage. The fixture's 1 GiB zstd window needs a budget of at least 1,120 MiB. External decoders on a user-supplied stdin pipeline have their own resource limits. Of the remaining bytes, one allocation unit is 1/80. The scan uses at most 29 units for page data and its sharing window, with pages allocated on use. Emission releases the source maps before allocating its second window. The line cap is 1/128 of the remaining budget, the JSON node cap is 1/4096, and the nesting limit is 48. Oversized individual records fail. Unused space covers transient rendering, parser allocations, allocator and process overhead. The temporary filesystem needs room for the graph, payload, indexes, and requested outputs. Use a large local volume for a full run.

Scratch is private per invocation and is removed on success or handled error. File outputs stage beside the destination and publish with a no-clobber hard link, so the destination filesystem must support hard links. A forcibly killed process can leave its scratch directory or partial output behind.

## Binary archive

SBIRPACK v1 starts with the 16 bytes consisting of ASCII SBIRPACK, byte 1 and seven zero bytes. Each header is four little-endian u32 words. Rows use implicit increasing IDs per namespace. Names and levels begin at 1 and expressions at 0. Tags and field order are defined by src/model.rs and src/wire.rs. Ordinary apps, binders, projections, numeric names, lets, and small constant applications occupy exactly 16 bytes. UTF-8 strings, numeral strings, header/decl JSON and long universe lists follow their header padded to the next 16-byte boundary. Header word 2 (zero-based) gives the payload byte count, or the universe argument count for a constant. A single universe ID fits in word 3. Unpacking reproduces the emitted NDJSON bytes. The format carries data and has no checker or trust role.

## Reproducing measurements

bench.py observes Windows peak working sets with psutil in a separate Python process. It records elapsed nanoseconds, checker exit status, hashes, archive round-trip equality, and parent/decoder memory separately. Its temporary outputs are removed after measurement. The receipt in spine_bench/stream_bench_report.json distinguishes whole-slice, rooted and prefix runs. The prefix executes the actual scan and fingerprint path. Its byte denominator is decompressed input consumed.

