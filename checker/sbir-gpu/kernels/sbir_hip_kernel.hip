// sbir_hip_kernel.hip — Standalone pure-integer AMD HIP device kernel (zero STL, zero cmath!)
// Compiles cleanly on ROCm 6.4 (including MSVC 14.51 hosts) to a hashable `.hsaco` code object:
//   clang++ -x hip --cuda-device-only --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//           -DSBIR_HIP_NOGPUINC sbir_hip_kernel.hip -o sbir_gfx1100.hsaco

#ifdef SBIR_HIP_NOGPUINC
#define __host__ __attribute__((host))
#define __device__ __attribute__((device))
#define __global__ __attribute__((global))
#endif

#include "../kernels/sbir_gpu_core.h"

extern "C" __global__ void k_check_sbir_stratum_c(
    const uint8_t* buf,
    uint32_t step_count,
    uint32_t target_level,
    uint32_t block_dim_x,
    sbir_gpu::StepVerdict* out_verdicts
) {
#ifdef SBIR_HIP_NOGPUINC
    uint32_t idx = __builtin_amdgcn_workgroup_id_x() * block_dim_x + __builtin_amdgcn_workitem_id_x();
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
