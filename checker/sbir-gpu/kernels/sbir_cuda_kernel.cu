// sbir_cuda_kernel.cu — Standalone pure-integer NVIDIA CUDA device kernel (zero STL, zero floats!)
// Compiles cleanly to a hashable PTX/CUBIN artifact via:
//   nvcc --ptx -O3 -std=c++17 -arch=sm_80 sbir_cuda_kernel.cu -o sbir_sm80.ptx
// or via Clang NVPTX backend when installed:
//   clang++ -x cuda --cuda-device-only --cuda-gpu-arch=sm_80 -S -nocudainc -nocudalib -O3 \
//           -DSBIR_CUDA_NOCUDAINC sbir_cuda_kernel.cu -o sbir_sm80.ptx

#ifdef SBIR_CUDA_NOCUDAINC
#define __host__ __attribute__((host))
#define __device__ __attribute__((device))
#define __global__ __attribute__((global))
#define SBIR_HIP_NOGPUINC 1
#endif

#include "../kernels/sbir_gpu_core.h"

extern "C" __global__ void k_check_sbir_stratum_cuda(
    const uint8_t* buf,
    uint32_t step_count,
    uint32_t target_level,
    uint32_t block_dim_x,
    sbir_gpu::StepVerdict* out_verdicts
) {
#ifdef SBIR_CUDA_NOCUDAINC
    uint32_t idx = __nvvm_read_ptx_sreg_ctaid_x() * block_dim_x + __nvvm_read_ptx_sreg_tid_x();
#else
    uint32_t idx = blockIdx.x * blockDim.x + threadIdx.x;
#endif
    if (idx >= step_count) return;
    sbir_gpu::SectionInfo s_steps = sbir_gpu::get_sec(buf, sbir_gpu::SEC_STEPS);
    uint32_t level = sbir_gpu::rd_u32(buf, s_steps.offset + idx * 48 + 4);
    if (level == target_level) {
        out_verdicts[idx] = sbir_gpu::check_step_device(buf, idx);
    }
}
