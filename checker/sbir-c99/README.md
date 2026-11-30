# `sbir-c99` — Strict ISO C99 CompCert-Ready SBIR v1 Micro-Checker

A zero-allocation, zero-recursion, zero-float, zero-UB ISO C99 micro-checker for `SBIR v1` certificates, paired with CBMC bounded model checking harnesses.

## Properties
- **Strict ISO C99**: Compiles cleanly with `-std=c99 -Wall -Wextra -Werror -pedantic` under both `gcc` and `clang`, as well as `-fsanitize=undefined,address`.
- **No dynamic memory**: Zero `malloc`/`free`/`calloc`/`realloc`.
- **No floating-point**: Zero `float`/`double` types or operations anywhere.
- **No recursion**: Explicit bounded traversal stacks for AST/level equality, substitution, shifting, and universe-level `IMax` case-splitting.
- **Exit codes**: `0` = Accept, `1` = Reject, `2` = Inconclusive.

## Build & Run
```sh
gcc -std=c99 -O2 -Wall -Wextra -Werror -pedantic sbir_micro.c sbir_micro_cli.c -o build/sbir_micro_gcc.exe
clang -std=c99 -O2 -Wall -Wextra -Werror -pedantic sbir_micro.c sbir_micro_cli.c -o build/sbir_micro_clang.exe
gcc -std=c99 -O2 -Wall -Wextra -Werror -pedantic sbir_micro.c cbmc_harness.c -o build/cbmc_harness.exe
```
