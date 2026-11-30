// gpu_slot_win.h — Shared 3-slot Windows semaphore + legacy exclusive mutex guard
// Implements workspace AGENTS.md GPU coordination protocol before loading/calling GPU runtime.
#pragma once

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#include <stdio.h>

struct GpuSlotLease {
    HANDLE sem = nullptr;
    bool held = false;

    bool acquire() {
        // Respect legacy exclusive mutex if held by an exclusive job
        HANDLE mtx = OpenMutexA(SYNCHRONIZE, FALSE, "Global\\CodexThetaDisplayRecoveryGPU-v1");
        if (mtx != nullptr) {
            WaitForSingleObject(mtx, INFINITE);
            ReleaseMutex(mtx);
            CloseHandle(mtx);
        }
        sem = CreateSemaphoreA(nullptr, 3, 3, "Global\\CodexThetaDisplayGPU-slots-v1");
        if (sem == nullptr) {
            fprintf(stderr, "Failed to open/create GPU slot semaphore (err=%lu)\n", GetLastError());
            return false;
        }
        DWORD w = WaitForSingleObject(sem, INFINITE);
        if (w != WAIT_OBJECT_0) {
            CloseHandle(sem);
            sem = nullptr;
            return false;
        }
        held = true;
        return true;
    }

    ~GpuSlotLease() {
        if (held && sem != nullptr) {
            ReleaseSemaphore(sem, 1, nullptr);
            CloseHandle(sem);
            held = false;
            sem = nullptr;
        }
    }
};
#else
struct GpuSlotLease {
    bool acquire() { return true; }
};
#endif
