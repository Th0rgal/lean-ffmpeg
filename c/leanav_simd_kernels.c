/*
 * Irreducible C-ABI / POSIX / LLVM-LNIR Glue (`c/leanav_simd_kernels.c`)
 *
 * All media domain logic, codec/container parsing, ISO BMFF box patching,
 * pixel-domain scaling/tonemapping/CSC, and acceptance metrics live in pure
 * Lean 4 (`LeanAV/` modules). This file contains only the irreducible C glue:
 *   1. Phase 5 FFI ABI contract shims (`leanav_c_verify_plane_ffi_contract`,
 *      `leanav_c_ffi_abi_version`, `leanav_c_ffi_cancel_gate` with `__ATOMIC_SEQ_CST` fence,
 *      `leanav_c_ffi_probe_mp4_contract` with borrowed `lean_inc`).
 *   2. Zero-copy `lean_sarray_object` (`ByteArray`) pointer bridge to the 46
 *      `LNIR_WIRE_V1` kernels and 14 thin 2D/reduction/filter/16-bit outer shells (`leanav_c_exec_lnir_*_ba`).
 *   3. `pwrite` positional window I/O and non-spawning POSIX/runtime process stubs
 *      so static linking pulls zero process-spawning archive members.
 */
#ifndef __APPLE__
#define _GNU_SOURCE
#endif
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <arpa/inet.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <pthread.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif
#ifdef __APPLE__
#include <TargetConditionals.h>
#include <sys/clonefile.h>
#define LEANAV_MSG_NOSIGNAL 0
#define LEANAV_LS_CLONE(s, d) (clonefile(s, d, 0) == 0 ? 0 : link(s, d))
#define LEANAV_LS_FSYNC(fd) (fcntl(fd, F_BARRIERFSYNC) < 0 && fsync(fd) < 0)
static inline int leanav_ls_accept(int lfd) {
    int c = accept(lfd, NULL, NULL);
    if (c >= 0) fcntl(c, F_SETFD, FD_CLOEXEC);
    return c;
}
#else
#define LEANAV_MSG_NOSIGNAL MSG_NOSIGNAL
#define LEANAV_LS_CLONE(s, d) link(s, d)
#define LEANAV_LS_FSYNC(fd) (fsync(fd) < 0)
static inline int leanav_ls_accept(int lfd) {
    return accept4(lfd, NULL, NULL, SOCK_CLOEXEC);
}
#endif
int rename(const char *, const char *);
#ifndef LEANAV_ZERO_EXEC_STUB_ONLY
#if defined(__GLIBC__)
#include <malloc.h>
__attribute__((constructor))
static void leanav_init_glibc_malloc_arena(void) {
    mallopt(M_MMAP_THRESHOLD, 64 * 1024 * 1024);
    mallopt(M_TRIM_THRESHOLD, 128 * 1024 * 1024);
}
#endif

/*
 * Wave 51 (P4): Certified C-ABI / FFI Plane Contract Guard (`leanav_c_verify_plane_ffi_contract`):
 * Checks `lean_is_exclusive(ba)` (`m_rc == 1`) when `require_exclusive != 0` and delegates
 * geometry/alignment/tail-padding verification to `@[export leanav_lean_verify_plane_ffi_contract]`.
 */
extern uint32_t leanav_lean_verify_plane_ffi_contract(
    size_t actual_cap,
    size_t w,
    size_t h,
    size_t stride,
    size_t bytes_per_sample,
    size_t simd_vec_bytes
);

LEAN_EXPORT uint32_t leanav_c_verify_plane_ffi_contract(
    b_lean_obj_arg ba,
    size_t w,
    size_t h,
    size_t stride,
    size_t bytes_per_sample,
    size_t simd_vec_bytes,
    uint32_t require_exclusive
) {
    if (require_exclusive != 0u && !lean_is_exclusive((lean_object *)ba)) return 0u;
    return leanav_lean_verify_plane_ffi_contract(
        lean_sarray_size(ba), w, h, stride, bytes_per_sample, simd_vec_bytes
    );
}

/*
 * Phase 5 (Wave G): Borrowed-ABI C shims delegating to pure Lean 4 `@[export]` functions in `LeanAV/PlanIR.lean`.
 */
extern uint32_t leanav_lean_ffi_abi_version(lean_obj_arg unit);
extern uint32_t leanav_lean_ffi_cancel_gate(uint32_t cancel_flag, uint32_t frames_done, uint32_t max_frames);
extern uint64_t leanav_lean_ffi_probe_mp4_contract(lean_obj_arg ba, size_t max_read_bytes);

LEAN_EXPORT uint32_t leanav_c_ffi_abi_version(lean_obj_arg unit) {
    return leanav_lean_ffi_abi_version(unit);
}

LEAN_EXPORT uint32_t leanav_c_ffi_cancel_gate(
    uint32_t cancel_flag,
    uint32_t frames_done,
    uint32_t max_frames
) {
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    return leanav_lean_ffi_cancel_gate(cancel_flag, frames_done, max_frames);
}

LEAN_EXPORT uint64_t leanav_c_ffi_probe_mp4_contract(
    b_lean_obj_arg ba,
    size_t max_read_bytes
) {
    lean_inc(ba);
    return leanav_lean_ffi_probe_mp4_contract(ba, max_read_bytes);
}

/* ============================================================================
 * C-ABI Runtime Bridge to `lean-native-core`-Compiled LNIR Kernels (`c/leanav_lnir_kernels.h`)
 * ============================================================================
 */
#include "leanav_lnir_kernels.h"

static inline lean_obj_res leanav_clone_ba(lean_obj_arg ba) {
    size_t sz = lean_sarray_size(ba);
    lean_object *out = lean_alloc_sarray(1, sz, sz);
    if (sz > 0) {
        memcpy(lean_sarray_cptr(out), lean_sarray_cptr(ba), sz);
    }
    lean_dec(ba);
    return out;
}

LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_unary_ba(
    uint32_t kernel_id,
    lean_obj_arg ba0,
    uint64_t arg0,
    uint64_t arg1
) {
    size_t init_sz = lean_sarray_size(ba0);
    if (init_sz == 0 || (init_sz & 7u) != 0u) {
        return ba0;
    }
    if (!lean_is_exclusive(ba0)) {
        ba0 = leanav_clone_ba(ba0);
    }
    lean_sarray_object *s0 = lean_to_sarray(ba0);
    size_t byte_sz = s0->m_size;
    size_t n_lanes = byte_sz >> 3;
    s0->m_size = n_lanes;
    switch (kernel_id) {
        case 0u: (void)swscale_luma_gain_bias_simd(ba0, arg0, arg1); break;
        case 1u: (void)prores_qscale_map_simd(ba0); break;
        case 2u: (void)boxblur_div9_recip_shift_simd(ba0); break;
        case 3u: (void)pq10_studio_clamp_select_simd(ba0); break;
        case 4u: (void)extract_u16le_msb8_simd(ba0); break;
        case 5u: (void)luma_stats_moments_simd(ba0); break;
        case 6u: (void)bilinear_q8_clamp10_simd(ba0); break;
        default: break;
    }
    s0->m_size = byte_sz;
    return ba0;
}

LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_binary_ba(
    uint32_t kernel_id,
    lean_obj_arg ba0,
    b_lean_obj_arg ba1
) {
    size_t sz0 = lean_sarray_size(ba0);
    size_t sz1 = lean_sarray_size(ba1);
    size_t min_sz = (sz0 < sz1) ? sz0 : sz1;
    size_t n_lanes = min_sz >> 3;
    if (n_lanes == 0) {
        lean_dec(ba0);
        return lean_alloc_sarray(1, 0, 0);
    }
    if (!lean_is_exclusive(ba0) || (const void *)ba0 == (const void *)ba1) {
        ba0 = leanav_clone_ba(ba0);
    }
    lean_sarray_object *s0 = lean_to_sarray(ba0);
    s0->m_size = n_lanes;
    switch (kernel_id) {
        case 0u: (void)flac_lpc_autocorr_dot_simd(ba0, (void *)ba1); break;
        case 1u: (void)opus_celt_pvq_mix_saxpy_gpu(ba0, (void *)ba1); break;
        case 2u: (void)bframe_bipred_blend_gpu(ba0, (void *)ba1); break;
        case 3u: (void)hevc_sao_band_offset_add_gpu(ba0, (void *)ba1); break;
        case 4u: (void)aac_imdct_window_mul_gpu(ba0, (void *)ba1); break;
        case 5u: (void)swscale_down2x2_box_simd(ba0, (void *)ba1); break;
        case 6u: (void)swscale_down3to2_bilinear_simd(ba0, (void *)ba1); break;
        case 7u: (void)luma_stats_pack_simd(ba0, (void *)ba1); break;
        case 8u: (void)luma_acceptance_accum_simd(ba0, (void *)ba1); break;
        case 9u: (void)down2x2_fused_brightness_simd(ba0, (void *)ba1); break;
        case 10u: (void)yuv420p_studio_range_simd(ba0, (void *)ba1); break;
        case 11u: (void)bt2020_to_bt709_uv_simd(ba0, (void *)ba1); break;
        default: break;
    }
    s0->m_size = n_lanes << 3;
    return ba0;
}

LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_ternary_ba(
    uint32_t kernel_id,
    lean_obj_arg ba0,
    b_lean_obj_arg ba1,
    b_lean_obj_arg ba2
) {
    size_t sz0 = lean_sarray_size(ba0);
    size_t sz1 = lean_sarray_size(ba1);
    size_t sz2 = lean_sarray_size(ba2);
    size_t min_sz = sz0;
    if (sz1 < min_sz) min_sz = sz1;
    if (sz2 < min_sz) min_sz = sz2;
    size_t n_lanes = min_sz >> 3;
    if (n_lanes == 0) {
        lean_dec(ba0);
        return lean_alloc_sarray(1, 0, 0);
    }
    if (!lean_is_exclusive(ba0) || (const void *)ba0 == (const void *)ba1 || (const void *)ba0 == (const void *)ba2) {
        ba0 = leanav_clone_ba(ba0);
    }
    lean_object *ba2_eff = (lean_object *)ba2;
    int copied_ba2 = 0;
    if ((const void *)ba1 == (const void *)ba2) {
        lean_inc(ba2_eff);
        ba2_eff = leanav_clone_ba(ba2_eff);
        copied_ba2 = 1;
    }
    lean_sarray_object *s0 = lean_to_sarray(ba0);
    s0->m_size = n_lanes;
    switch (kernel_id) {
        case 0u: (void)av1_wiener_3tap_sym_gpu(ba0, (void *)ba1, (void *)ba2_eff); break;
        case 1u: (void)av1_cdef_fma_blend_gpu(ba0, (void *)ba1, (void *)ba2_eff); break;
        case 2u: (void)swscale_down3x3_box_simd(ba0, (void *)ba1, (void *)ba2_eff); break;
        case 3u: (void)av1_cdef_dir_filter_simd(ba0, (void *)ba1, (void *)ba2_eff); break;
        case 4u: (void)luma_acceptance_gate_simd(ba0, (void *)ba1, (void *)ba2_eff); break;
        case 5u: (void)bilinear_q8_blend_simd(ba0, (void *)ba1, (void *)ba2_eff); break;
        case 6u: (void)bilinear_q8_pack_simd(ba0, (void *)ba1, (void *)ba2_eff); break;
        case 7u: (void)av1_cdef_tap_simd(ba0, (void *)ba1, (void *)ba2_eff); break;
        case 8u: (void)down2x2_fused_eq_simd(ba0, (void *)ba1, (void *)ba2_eff); break;
        default: break;
    }
    s0->m_size = n_lanes << 3;
    if (copied_ba2) {
        lean_dec(ba2_eff);
    }
    return ba0;
}

static inline uint64_t leanav_scale2d_req_extent(uint32_t kernel_id, uint64_t d) {
    return (kernel_id <= 1u) ? (d * 2u)
         : (kernel_id == 2u) ? (d * 3u)
         : (kernel_id == 3u) ? ((d >> 1u) * 3u + ((d & 1u) ? 2u : 0u))
         : d;
}

LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_scale2d_ba(
    uint32_t kernel_id,
    b_lean_obj_arg src_ba,
    uint64_t src_stride,
    uint64_t dst_w,
    uint64_t dst_h,
    uint64_t p_alpha,
    uint64_t arg1
) {
    if (dst_w == 0 || dst_h == 0 || dst_w > 0x3FFFFFFFull || dst_h > 0x3FFFFFFFull) return lean_alloc_sarray(1, 0, 0);
    size_t total = (size_t)(dst_w * dst_h);
    lean_object *out = lean_alloc_sarray(1, total, total);
    uint8_t *dst_ptr = lean_sarray_cptr(out);
    uint64_t sh = leanav_scale2d_req_extent(kernel_id, dst_h);
    uint64_t mw = leanav_scale2d_req_extent(kernel_id, dst_w);
    uint64_t st = (kernel_id == 4u) ? dst_w : src_stride;
    uint64_t src_off = (kernel_id == 1u) ? 0u : p_alpha;
    uint64_t src_cap = (uint64_t)lean_sarray_size(src_ba);
    if (st < mw || st > 0x3FFFFFFFull) { memset(dst_ptr, 0, total); return out; }
    /* Dimension and stride caps above keep this footprint below UINT64_MAX. */
    uint64_t need = (sh - 1u) * st + mw;
    if (!(src_off <= src_cap && need <= src_cap - src_off)) { memset(dst_ptr, 0, total); return out; }
    const uint8_t *src_ptr = (const uint8_t *)lean_sarray_cptr(src_ba) + src_off;
    switch (kernel_id) {
        case 0u: lean_native_swscale_down2x2_u8(dst_ptr, src_ptr, src_stride, dst_w, dst_h); break;
        case 1u: lean_native_swscale_down2x2_fused_eq_u8(dst_ptr, src_ptr, src_stride, dst_w, dst_h, p_alpha, arg1); break;
        case 2u: lean_native_swscale_down3x3_u8(dst_ptr, src_ptr, src_stride, dst_w, dst_h); break;
        case 3u: lean_native_swscale_down3to2_u8(dst_ptr, src_ptr, src_stride, dst_w, dst_h); break;
        case 4u: lean_native_stencil2d_box3x3_u8(dst_ptr, src_ptr, dst_w, dst_h); break;
        default: memset(dst_ptr, 0, total); break;
    }
    return out;
}

/* Borrow the source slice; allocate only the destination. Invalid footprints
 * return an empty array. Bounds keep Q8 coordinate products within uint64_t. */
LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_bilinear_q8_off_ba(
    b_lean_obj_arg src_ba, uint64_t src_off, uint64_t src_w,
    uint64_t src_h, uint64_t src_stride, uint64_t dst_w, uint64_t dst_h
) {
    uint64_t cap = (uint64_t)lean_sarray_size(src_ba);
    if (!src_w || !src_h || src_w > 0xFFFFFFu || src_h > 0xFFFFFFu ||
        !dst_w || !dst_h || dst_w > 0xFFFFFFFFu || dst_h > 0xFFFFFFFFu ||
        src_stride < src_w || src_off > cap || src_w > cap - src_off ||
        src_h - 1u > (cap - src_off - src_w) / src_stride ||
        dst_w > (SIZE_MAX - sizeof(lean_sarray_object)) / dst_h)
        return lean_alloc_sarray(1, 0, 0);
    size_t total = (size_t)(dst_w * dst_h);
    lean_object *out = lean_alloc_sarray(1, total, total);
    lean_native_swscale_bilinear_q8_u8(lean_sarray_cptr(out),
        lean_sarray_cptr(src_ba) + src_off, src_w, src_h, src_stride, dst_w, dst_h);
    return out;
}

LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_scale2d_yuv420p_ba(
    uint32_t kernel_id,
    b_lean_obj_arg src_ba,
    uint64_t src_w,
    uint64_t src_h,
    uint64_t dst_w,
    uint64_t dst_h
) {
    if (dst_w < 2u || dst_h < 2u || (dst_w & 1u) != 0u || (dst_h & 1u) != 0u ||
        dst_w > 0x3FFFFFFFull || dst_h > 0x3FFFFFFFull) {
        return lean_alloc_sarray(1, 0, 0);
    }
    uint64_t dst_cw = dst_w >> 1u;
    uint64_t dst_ch = dst_h >> 1u;
    uint64_t dst_y = dst_w * dst_h;
    uint64_t dst_uv = dst_cw * dst_ch;
    uint64_t dst_total = dst_y + 2u * dst_uv;
    lean_obj_res out = lean_alloc_sarray(1, (size_t)dst_total, (size_t)dst_total);
    uint8_t *dst_ptr = lean_sarray_cptr(out);
    if ((kernel_id != 0u && kernel_id != 2u && kernel_id != 3u && kernel_id != 5u) ||
        src_w < 2u || src_h < 2u || (src_w & 1u) != 0u || (src_h & 1u) != 0u ||
        src_w > 0x3FFFFFFFull || src_h > 0x3FFFFFFFull ||
        (kernel_id == 5u && (src_w > 0xFFFFFFu || src_h > 0xFFFFFFu))) {
        memset(dst_ptr, 0, (size_t)dst_total);
        return out;
    }
    uint64_t src_cw = src_w >> 1u;
    uint64_t src_ch = src_h >> 1u;
    uint64_t src_y = src_w * src_h;
    uint64_t src_uv = src_cw * src_ch;
    uint64_t src_total = src_y + 2u * src_uv;
    uint64_t src_cap = (uint64_t)lean_sarray_size(src_ba);
    uint64_t y_mw = kernel_id == 5u ? src_w : leanav_scale2d_req_extent(kernel_id, dst_w);
    uint64_t y_sh = kernel_id == 5u ? src_h : leanav_scale2d_req_extent(kernel_id, dst_h);
    uint64_t c_mw = kernel_id == 5u ? src_cw : leanav_scale2d_req_extent(kernel_id, dst_cw);
    uint64_t c_sh = kernel_id == 5u ? src_ch : leanav_scale2d_req_extent(kernel_id, dst_ch);
    if (src_cap < src_total ||
        src_w < y_mw || src_h < y_sh || (y_sh - 1u) * src_w + y_mw > src_y ||
        src_cw < c_mw || src_ch < c_sh || (c_sh - 1u) * src_cw + c_mw > src_uv) {
        memset(dst_ptr, 0, (size_t)dst_total);
        return out;
    }
    const uint8_t *src_ptr = (const uint8_t *)lean_sarray_cptr(src_ba);
    const uint8_t *src_u = src_ptr + src_y;
    const uint8_t *src_v = src_u + src_uv;
    uint8_t *dst_u = dst_ptr + dst_y;
    uint8_t *dst_v = dst_u + dst_uv;
    switch (kernel_id) {
        case 5u:
            lean_native_swscale_bilinear_q8_u8(dst_ptr, src_ptr, src_w, src_h, src_w, dst_w, dst_h);
            lean_native_swscale_bilinear_q8_u8(dst_u, src_u, src_cw, src_ch, src_cw, dst_cw, dst_ch);
            lean_native_swscale_bilinear_q8_u8(dst_v, src_v, src_cw, src_ch, src_cw, dst_cw, dst_ch);
            break;
        case 0u:
            lean_native_swscale_down2x2_u8(dst_ptr, src_ptr, src_w, dst_w, dst_h);
            lean_native_swscale_down2x2_u8(dst_u, src_u, src_cw, dst_cw, dst_ch);
            lean_native_swscale_down2x2_u8(dst_v, src_v, src_cw, dst_cw, dst_ch);
            break;
        case 2u:
            lean_native_swscale_down3x3_u8(dst_ptr, src_ptr, src_w, dst_w, dst_h);
            lean_native_swscale_down3x3_u8(dst_u, src_u, src_cw, dst_cw, dst_ch);
            lean_native_swscale_down3x3_u8(dst_v, src_v, src_cw, dst_cw, dst_ch);
            break;
        case 3u:
            lean_native_swscale_down3to2_u8(dst_ptr, src_ptr, src_w, dst_w, dst_h);
            lean_native_swscale_down3to2_u8(dst_u, src_u, src_cw, dst_cw, dst_ch);
            lean_native_swscale_down3to2_u8(dst_v, src_v, src_cw, dst_cw, dst_ch);
            break;
        default:
            memset(dst_ptr, 0, (size_t)dst_total);
            break;
    }
    return out;
}

LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_cdef_ba(
    b_lean_obj_arg src_ba,
    uint64_t w,
    uint64_t h,
    uint64_t pri_str,
    uint64_t damping
) {
    size_t total = (size_t)(w * h);
    lean_object *out = lean_alloc_sarray(1, total, total);
    if (total == 0) return out;
    if (lean_sarray_size(src_ba) < total) { memset(lean_sarray_cptr(out), 0, total); return out; }
    lean_native_av1_cdef_filter_u8(lean_sarray_cptr(out), lean_sarray_cptr(src_ba), w, h, pri_str, damping);
    return out;
}

LEAN_EXPORT uint64_t leanav_c_exec_lnir_luma_stats_ba(
    b_lean_obj_arg src_ba,
    uint64_t n_pixels,
    uint64_t step
) {
    size_t sz = lean_sarray_size(src_ba);
    uint64_t eff_n = (n_pixels < (uint64_t)sz) ? n_pixels : (uint64_t)sz;
    if (eff_n == 0 || step == 0) return 0ull;
    return lean_native_luma_stats_u8(lean_sarray_cptr(src_ba), eff_n, step);
}

extern uint64_t leanav_lean_classify_luma_psnr_x10_u64(uint64_t total_sq_err, uint64_t total_pix);
extern uint64_t leanav_lean_pack_acceptance_metrics_u64(uint64_t max_block_sad, uint64_t psnr_x10, uint32_t dist_lt_black);

static uint64_t leanav_luma_acceptance_16x16_ba(
    b_lean_obj_arg src_ba,
    uint64_t src_w,
    uint64_t src_h,
    b_lean_obj_arg dst_ba,
    uint64_t dst_w,
    uint64_t dst_h,
    uint64_t pixel_bytes,
    void (*kernel)(const uint8_t *, uint64_t, uint64_t, const uint8_t *, uint64_t, uint64_t, uint64_t *)
) {
    if (dst_w < 16u || dst_h < 16u || src_w < 16u || src_h < 16u ||
        src_w > 0xFFFFFFull || src_h > 0xFFFFFFull ||
        dst_w > 0xFFFFFFull || dst_h > 0xFFFFFFull) {
        return leanav_lean_pack_acceptance_metrics_u64(0ull, 450ull, 1u);
    }
    /* Dimensions are bounded by 2^24-1; Q8 products and byte capacities fit UInt64. */
    uint64_t src_need = src_w * src_h * pixel_bytes;
    uint64_t dst_need = dst_w * dst_h * pixel_bytes;
    if ((uint64_t)lean_sarray_size(src_ba) < src_need ||
        (uint64_t)lean_sarray_size(dst_ba) < dst_need) {
        return 0ull;
    }
    uint64_t metrics[4] = {0ull, 0ull, 0ull, 1ull};
    kernel(
        lean_sarray_cptr(src_ba), src_w, src_h,
        lean_sarray_cptr(dst_ba), dst_w, dst_h,
        metrics
    );
    uint64_t psnr_x10 = leanav_lean_classify_luma_psnr_x10_u64(metrics[1], metrics[2]);
    return leanav_lean_pack_acceptance_metrics_u64(metrics[0], psnr_x10, (uint32_t)metrics[3]);
}

LEAN_EXPORT uint64_t leanav_c_exec_lnir_luma_acceptance_16x16_ba(
    b_lean_obj_arg src_ba, uint64_t src_w, uint64_t src_h,
    b_lean_obj_arg dst_ba, uint64_t dst_w, uint64_t dst_h
) {
    return leanav_luma_acceptance_16x16_ba(src_ba, src_w, src_h, dst_ba, dst_w, dst_h,
        1u, lean_native_luma_acceptance_16x16_u8);
}

LEAN_EXPORT uint64_t leanav_c_exec_lnir_luma_acceptance_16x16_u16le_ba(
    b_lean_obj_arg src_ba, uint64_t src_w, uint64_t src_h,
    b_lean_obj_arg dst_ba, uint64_t dst_w, uint64_t dst_h
) {
    return leanav_luma_acceptance_16x16_ba(src_ba, src_w, src_h, dst_ba, dst_w, dst_h,
        2u, lean_native_luma_acceptance_16x16_u16le);
}

/* Owned packed input; reuse only an exclusive, exact-size array. */
LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_apply_filters_yuv420p_ba(
    lean_obj_arg src_ba, uint64_t y_len, uint64_t uv_len, uint32_t flags
) {
    size_t cap = lean_sarray_size(src_ba);
    if (y_len > cap || uv_len > (cap - y_len) / 2u) {
        lean_dec_ref(src_ba);
        return lean_alloc_sarray(1, 0, 0);
    }
    size_t total = (size_t)(y_len + 2u * uv_len);
    if (cap == total && lean_is_exclusive(src_ba)) {
        lean_native_apply_filters_yuv420p_u8(
            lean_sarray_cptr(src_ba), lean_sarray_cptr(src_ba),
            (int64_t)y_len, (int64_t)uv_len, (int64_t)flags);
        return src_ba;
    }
    lean_obj_res out = lean_alloc_sarray(1, total, total);
    lean_native_apply_filters_yuv420p_u8(
        lean_sarray_cptr(src_ba), lean_sarray_cptr(out), y_len, uv_len, flags);
    lean_dec_ref(src_ba);
    return out;
}

/* Packed U16LE planes: validation and allocation only; DSP lives in LLVM. */
LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_scale2d_yuv420p10le_ba(
    b_lean_obj_arg src_ba, uint64_t sw, uint64_t sh, uint64_t dw, uint64_t dh) {
    if (sw < 2 || sh < 2 || dw < 2 || dh < 2 || ((sw | sh | dw | dh) & 1) ||
        sw > 0xFFFFFF || sh > 0xFFFFFF || dw > 0x3FFFFFFF || dh > 0x3FFFFFFF)
        return lean_alloc_sarray(1, 0, 0);
    uint64_t sy = sw * sh * 2, suv = (sw / 2) * (sh / 2) * 2;
    uint64_t dy = dw * dh * 2, duv = (dw / 2) * (dh / 2) * 2;
    uint64_t total = dy + 2 * duv;
    if (sy + 2 * suv > lean_sarray_size(src_ba) || total > SIZE_MAX - sizeof(lean_sarray_object))
        return lean_alloc_sarray(1, 0, 0);
    lean_object *out = lean_alloc_sarray(1, total, total);
    const uint8_t *src = lean_sarray_cptr(src_ba);
    uint8_t *dst = lean_sarray_cptr(out);
    lean_native_swscale_bilinear_q8_u16le(src, dst, sw, sh, dw, dh);
    lean_native_swscale_bilinear_q8_u16le(src + sy, dst + dy, sw / 2, sh / 2, dw / 2, dh / 2);
    lean_native_swscale_bilinear_q8_u16le(src + sy + suv, dst + dy + duv, sw / 2, sh / 2, dw / 2, dh / 2);
    return out;
}

LEAN_EXPORT uint64_t leanav_c_exec_lnir_luma_stats_u16le_ba(
    b_lean_obj_arg src_ba, uint64_t n_pixels, uint64_t step) {
    uint64_t cap = lean_sarray_size(src_ba) / 2;
    uint64_t n = n_pixels < cap ? n_pixels : cap;
    return lean_native_luma_stats_u16le(lean_sarray_cptr(src_ba), n, step);
}

LEAN_EXPORT lean_obj_res leanav_c_exec_lnir_extract_u16le_msb8_ba(
    b_lean_obj_arg src_ba, uint64_t n_pixels) {
    uint64_t cap = lean_sarray_size(src_ba) / 2;
    uint64_t n = n_pixels < cap ? n_pixels : cap;
    lean_object *out = lean_alloc_sarray(1, n, n);
    lean_native_extract_u16le_msb8(lean_sarray_cptr(src_ba), lean_sarray_cptr(out), n);
    return out;
}

/* Irreducible positional file I/O; all box logic remains in Lean. */
LEAN_EXPORT lean_obj_res leanav_c_write_window(b_lean_obj_arg path, uint64_t offset,
                                               b_lean_obj_arg bytes, lean_obj_arg world) {
    (void)world;
    int fd = open(lean_string_cstr(path), O_RDWR);
    if (fd < 0) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(strerror(errno))));
    size_t done = 0, len = lean_sarray_size(bytes);
    int err = 0;
    while (done < len) {
        ssize_t n = pwrite(fd, lean_sarray_cptr(bytes) + done, len - done, (off_t)(offset + done));
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) { err = n < 0 ? errno : EIO; break; }
        done += (size_t)n;
    }
    if (!err && fsync(fd) < 0) err = errno;
    if (close(fd) < 0 && !err) err = errno;
    if (err) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(strerror(err))));
    return lean_io_result_mk_ok(lean_box(0));
}
#endif /* !LEANAV_ZERO_EXEC_STUB_ONLY */

#ifdef LEANAV_ZERO_EXEC_STUB_ONLY
/* Non-spawning POSIX & Lean/libuv runtime stubs (prevents linker from extracting
 * process-spawning archive members from liblean_sys_shim.a, libleanrt.a, and libuv.a). */
static inline lean_obj_res leanav_ls_pack(int64_t rc) {
    return lean_io_result_mk_ok(lean_box_uint64(
        rc < 0 ? ((1ULL << 63) | ((uint64_t)(uint32_t)errno << 32))
               : ((uint64_t)rc & 0x7FFFFFFFFFFFFFFFULL)));
}
static inline int64_t leanav_ls_fail_close(int fd) {
    int e = errno;
    close(fd);
    errno = e;
    return -1;
}
LEAN_EXPORT lean_obj_res leansys_open_flock(b_lean_obj_arg path, uint8_t wr, uint8_t ex, uint32_t aux) {
    struct stat st;
    if (wr == 3) return leanav_ls_pack(close((int)aux));
    if (wr == 7) return leanav_ls_pack(fstat((int)aux, &st) < 0 ? -1 : st.st_size);
    if (wr >= 7) { errno = ENOSYS; return leanav_ls_pack(-1); }
    int flags = O_CLOEXEC | (wr ? O_RDWR : O_RDONLY);
    if (wr && wr != 5) flags |= O_CREAT;
    if (wr == 2) flags |= O_APPEND;
    if (wr == 4) flags |= O_TRUNC;
    if (ex == 2) flags |= O_EXCL;
    int fd = open(lean_string_cstr(path), flags, wr == 1 && aux == 444 ? 0444 : 0644);
    return leanav_ls_pack(fd >= 0 && ex == 1 && flock(fd, LOCK_EX | (aux ? LOCK_NB : 0)) < 0 ? leanav_ls_fail_close(fd) : fd);
}
LEAN_EXPORT lean_obj_res leansys_fs_clone_or_link(b_lean_obj_arg src, b_lean_obj_arg dst, uint8_t op) {
    const char *s = lean_string_cstr(src), *d = lean_string_cstr(dst);
    struct stat st;
    switch (op) {
    case 0: unlink(d); return leanav_ls_pack(link(s, d));
    case 1: return leanav_ls_pack(rename(s, d));
    case 2: return leanav_ls_pack(chmod(s, 0444));
    case 3: return leanav_ls_pack(stat(s, &st) < 0 ? -1 : st.st_size);
    case 5: unlink(d); return leanav_ls_pack(LEANAV_LS_CLONE(s, d));
    case 6: return leanav_ls_pack(unlink(s));
    default: errno = ENOSYS; return leanav_ls_pack(-1);
    }
}
LEAN_EXPORT lean_obj_res leansys_write_all(uint32_t fd, b_lean_obj_arg ba, size_t off, size_t len, uint8_t do_sync) {
    if (do_sync > 1) { errno = ENOSYS; return leanav_ls_pack(-1); }
    size_t sz = lean_sarray_size(ba);
    if (off > sz || len > sz - off) { errno = EINVAL; return leanav_ls_pack(-1); }
    for (const uint8_t *p = lean_sarray_cptr(ba) + off, *end = p + len; p < end;) {
        ssize_t w = send((int)fd, p, (size_t)(end - p), LEANAV_MSG_NOSIGNAL);
        if (w < 0 && (errno == ENOTSOCK || errno == EBADF || errno == EINVAL))
            w = write((int)fd, p, (size_t)(end - p));
        if (w < 0) { if (errno == EINTR) continue; return leanav_ls_pack(-1); }
        p += (size_t)w;
    }
    return leanav_ls_pack((do_sync && LEANAV_LS_FSYNC((int)fd)) ? -1 : (int64_t)len);
}
LEAN_EXPORT lean_obj_res leansys_pread_ba(uint32_t fd, uint64_t off, size_t max_len) {
    lean_object *ba = lean_alloc_sarray(1, 0, max_len);
    ssize_t n = (off == UINT64_MAX) ? read((int)fd, lean_sarray_cptr(ba), max_len)
                                    : pread((int)fd, lean_sarray_cptr(ba), max_len, (off_t)off);
    if (n > 0) lean_sarray_set_size(ba, (size_t)n);
    return lean_io_result_mk_ok(ba);
}
LEAN_EXPORT lean_obj_res leansys_spawn_group(b_lean_obj_arg cmd, b_lean_obj_arg args,
        b_lean_obj_arg ro, b_lean_obj_arg rw, uint8_t confine) {
    (void)ro; (void)rw; (void)confine;
    (void)cmd; (void)args; errno = ENOSYS; return leanav_ls_pack(-1);
}
LEAN_EXPORT lean_obj_res leansys_kill_wait_group(uint32_t pid, uint32_t sig, uint8_t nohang) {
    if (sig > 0 && pid > 1) kill(-(pid_t)pid, (int)sig);
    int st = 0;
    pid_t r = waitpid((pid_t)pid, &st, nohang ? WNOHANG : 0);
    return leanav_ls_pack(r <= 0 ? r : ((int64_t)r << 16) | (WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st)));
}
LEAN_EXPORT lean_obj_res leansys_net_listen(b_lean_obj_arg host, uint16_t port, uint32_t backlog) {
#ifdef __APPLE__
    int fd = socket(AF_INET, SOCK_STREAM, 0), one = 1;
    if (fd < 0) return leanav_ls_pack(-1);
    fcntl(fd, F_SETFD, FD_CLOEXEC);
#else
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0), one = 1;
    if (fd < 0) return leanav_ls_pack(-1);
#endif
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    struct sockaddr_in a = { .sin_family = AF_INET, .sin_port = htons(port) };
    socklen_t al = sizeof(a);
    if (inet_pton(AF_INET, lean_string_cstr(host), &a.sin_addr) <= 0)
        a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if ((backlog == 0 ? connect(fd, (struct sockaddr *)&a, al)
                      : (bind(fd, (struct sockaddr *)&a, al) | listen(fd, (int)backlog))) < 0)
        return leanav_ls_pack(leanav_ls_fail_close(fd));
    getsockname(fd, (struct sockaddr *)&a, &al);
    return leanav_ls_pack(backlog == 0 ? fd : (((int64_t)ntohs(a.sin_port) << 32) | (uint32_t)fd));
}
LEAN_EXPORT lean_obj_res leansys_net_accept_poll(uint32_t lfd, uint32_t timeout_ms, uint8_t poll_only) {
    struct pollfd p = { .fd = (int)lfd, .events = POLLIN };
    int r = poll(&p, 1, (int)timeout_ms);
    return leanav_ls_pack(r <= 0 ? (r == 0 ? (errno = EAGAIN, -1) : -1) : (poll_only ? (p.revents & POLLIN ? 1 : 0) : leanav_ls_accept((int)lfd)));
}
void _ZN4lean18initialize_processEv(void) {}
void _ZN4lean24initialize_libuv_processEv(void) {}
void _ZN4lean16finalize_processEv(void) {}
LEAN_EXPORT lean_obj_res lean_io_process_get_current_dir(void) {
    char buf[4096];
    if (getcwd(buf, sizeof(buf))) return lean_io_result_mk_ok(lean_mk_string(buf));
    return lean_io_result_mk_error(lean_decode_io_error(errno, NULL));
}
LEAN_EXPORT lean_obj_res lean_io_process_set_current_dir(b_lean_obj_arg dir) {
    if (chdir(lean_string_cstr(dir)) == 0) return lean_io_result_mk_ok(lean_box(0));
    return lean_io_result_mk_error(lean_decode_io_error(errno, dir));
}
LEAN_EXPORT uint32_t lean_io_process_get_pid(void) { return (uint32_t)getpid(); }
LEAN_EXPORT uint64_t lean_io_get_tid(void) {
#ifdef __APPLE__
    uint64_t tid = 0; pthread_threadid_np(NULL, &tid); return tid;
#elif defined(__linux__)
    return (uint64_t)(pid_t)syscall(SYS_gettid);
#else
    return 0;
#endif
}
LEAN_EXPORT lean_obj_res lean_io_process_spawn(lean_obj_arg args) {
    lean_dec_ref(args);
    return lean_io_result_mk_error(lean_decode_io_error(ENOSYS, NULL));
}
LEAN_EXPORT lean_obj_res lean_io_process_child_wait(b_lean_obj_arg s, b_lean_obj_arg c) {
    (void)s; (void)c; return lean_io_result_mk_error(lean_decode_io_error(ENOSYS, NULL));
}
LEAN_EXPORT lean_obj_res lean_io_process_child_try_wait(b_lean_obj_arg s, b_lean_obj_arg c) {
    (void)s; (void)c; return lean_io_result_mk_error(lean_decode_io_error(ENOSYS, NULL));
}
LEAN_EXPORT lean_obj_res lean_io_process_child_kill(b_lean_obj_arg s, b_lean_obj_arg c) {
    (void)s; (void)c; return lean_io_result_mk_error(lean_decode_io_error(ENOSYS, NULL));
}
LEAN_EXPORT uint32_t lean_io_process_child_pid(b_lean_obj_arg s, b_lean_obj_arg c) {
    (void)s; (void)c; return 0;
}
LEAN_EXPORT lean_obj_res lean_io_process_child_take_stdin(b_lean_obj_arg s, lean_obj_arg c) {
    (void)s; lean_dec_ref(c); return lean_io_result_mk_error(lean_decode_io_error(ENOSYS, NULL));
}
int uv__process_init(void *loop) { (void)loop; return 0; }
void uv__process_close(void *handle) { (void)handle; }
void uv__wait_children(void *loop) { (void)loop; }
int uv_kill(int pid, int signum) { (void)pid; (void)signum; return -ENOSYS; }
int uv_process_kill(void *process, int signum) { (void)process; (void)signum; return -ENOSYS; }
int uv_spawn(void *loop, void *handle, const void *options) { (void)loop; (void)handle; (void)options; return -ENOSYS; }
/* Lean 4.36's ld.lld retains libuv's process member (uv__io_fork -> fork) even
 * though uv_spawn above replaces the spawn entrypoint. Provide a fail-closed
 * fork so that undefined-symbol scan stays empty and no child is created. */
pid_t fork(void) { errno = ENOSYS; return -1; }
/* Lean 4.37 links CaDiCaL file I/O, which references execv. */
int execv(const char *path, char *const argv[]) { (void)path; (void)argv; errno = ENOSYS; return -1; }
#endif /* LEANAV_ZERO_EXEC_STUB_ONLY */

