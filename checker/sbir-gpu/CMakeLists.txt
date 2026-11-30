cmake_minimum_required(VERSION 3.21)
project(sbir_gpu LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)

option(SBIR_ENABLE_HOST "Build portable CPU reference of GPU kernel" ON)
option(SBIR_ENABLE_HIP "Build AMD ROCm HIP GPU runner" OFF)
option(SBIR_ENABLE_CUDA "Build NVIDIA CUDA GPU runner" OFF)

if(SBIR_ENABLE_HOST)
    add_executable(sbir_host_ref src/sbir_host_ref.cpp)
    target_include_directories(sbir_host_ref PRIVATE kernels src)
endif()

if(SBIR_ENABLE_HIP)
    enable_language(HIP)
    add_executable(sbir_hip_runner src/sbir_hip_runner.hip)
    target_include_directories(sbir_hip_runner PRIVATE kernels src)
endif()

if(SBIR_ENABLE_CUDA)
    enable_language(CUDA)
    set(CMAKE_CUDA_STANDARD 17)
    add_executable(sbir_cuda_runner src/sbir_cuda_runner.cu)
    target_include_directories(sbir_cuda_runner PRIVATE kernels src)
    set_target_properties(sbir_cuda_runner PROPERTIES CUDA_ARCHITECTURES "80;86;89;90")
endif()
