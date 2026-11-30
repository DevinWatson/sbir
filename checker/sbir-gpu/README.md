# `sbir-gpu` — Portable AMD HIP + NVIDIA CUDA + Host C++ SBIR v1 Checker

Single-source pure-integer GPU verifier (`kernels/sbir_gpu_core.h`) with **zero floating-point operations** and **zero heap allocation**.

## Backends

| Backend | Source | Build Command |
|---|---|---|
| **AMD ROCm HIP** | `kernels/sbir_hip_kernel.hip` + `src/sbir_hip_host.cpp` (or `src/sbir_hip_runner.hip` on Linux) | `clang++ -x hip --cuda-device-only --offload-arch=gfx1100 -nogpuinc -nogpulib -DSBIR_HIP_NOGPUINC -O3 -std=c++17 kernels/sbir_hip_kernel.hip -o build/sbir_gfx1100.hsaco` then `g++ -O3 -std=c++17 src/sbir_hip_host.cpp -o build/sbir_hip_host.exe` |
| **NVIDIA CUDA** | `src/sbir_cuda_runner.cu` | `nvcc -O3 -std=c++17 -arch=sm_80 src/sbir_cuda_runner.cu -o build/sbir_cuda_runner` (or CMake `-DSBIR_ENABLE_CUDA=ON`) |
| **Portable Host C++** | `src/sbir_host_ref.cpp` | `g++ -O3 -std=c++17 src/sbir_host_ref.cpp -o build/sbir_host_ref` |

## Trust Framing

Bit-identical CPU/GPU replay verifies **implementation and hardware agreement** and unlocks parallel lockstep throughput across dependency strata. Specification soundness rests on the Lean 4 reflection proofs, hostile mutant suites, and `leanprover/lean-kernel-arena` comparators. Any `DEVICE_LIMIT`, `LIMB_OVERFLOW`, or `STEP_BUDGET` yields exit/verdict `2` (`INCONCLUSIVE`), never `0` (`ACCEPT`).
