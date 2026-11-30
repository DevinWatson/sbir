// sbir_hip_batch_kernel.hip — Batched pure-integer AMD HIP device kernel (1 thread per certificate)
// Compiles cleanly on ROCm 6.4 to a hashable `.hsaco` code object:
//   clang++ -x hip --cuda-device-only --offload-arch=gfx1100 -nogpuinc -nogpulib -O3 \
//           -DSBIR_HIP_NOGPUINC -std=c++17 sbir_hip_batch_kernel.hip -o sbir_batch_gfx1100.hsaco

#if defined(SBIR_HIP_NOGPUINC) || defined(SBIR_CUDA_NOCUDAINC)
#define __host__ __attribute__((host))
#define __device__ __attribute__((device))
#define __global__ __attribute__((global))
#endif

#include "sbir_gpu_core.h"

extern "C" __global__ void k_verify_sbir_batch(
    const uint8_t* certs_buf,
    const uint64_t* offsets,
    const uint32_t* lengths,
    uint32_t num_certs,
    uint32_t block_dim_x,
    sbir_gpu::StepVerdict* out_verdicts
) {
#if defined(SBIR_HIP_NOGPUINC)
    uint32_t tid = __builtin_amdgcn_workgroup_id_x() * block_dim_x + __builtin_amdgcn_workitem_id_x();
#elif defined(SBIR_CUDA_NOCUDAINC)
    uint32_t tid = __nvvm_read_ptx_sreg_ctaid_x() * block_dim_x + __nvvm_read_ptx_sreg_tid_x();
#else
    uint32_t tid = blockIdx.x * blockDim.x + threadIdx.x;
#endif
    if (tid >= num_certs) return;

    const uint8_t* buf = certs_buf + offsets[tid];
    uint32_t len = lengths[tid];

    sbir_gpu::StepVerdict fv = sbir_gpu::validate_sbir_buffer(buf, static_cast<size_t>(len));
    if (fv.status != sbir_gpu::VERDICT_ACCEPT) {
        out_verdicts[tid] = fv;
        return;
    }

    sbir_gpu::SectionInfo s_steps = sbir_gpu::get_sec(buf, sbir_gpu::SEC_STEPS);
    uint32_t step_count = s_steps.count;
    uint32_t agg_status = sbir_gpu::VERDICT_ACCEPT;
    uint32_t first_code = sbir_gpu::CODE_OK;
    for (uint32_t i = 0; i < step_count; ++i) {
        sbir_gpu::StepVerdict v = sbir_gpu::check_step_device(buf, i);
        if (v.status == sbir_gpu::VERDICT_REJECT) {
            agg_status = sbir_gpu::VERDICT_REJECT;
            first_code = v.code;
        } else if (v.status == sbir_gpu::VERDICT_INCONCLUSIVE && agg_status == sbir_gpu::VERDICT_ACCEPT) {
            agg_status = sbir_gpu::VERDICT_INCONCLUSIVE;
            first_code = v.code;
        }
    }
    out_verdicts[tid] = {agg_status, first_code};
}
