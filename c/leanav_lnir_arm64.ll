; ModuleID = 'LeanAV.DSP.Kernels.optimized'
source_filename = "LeanAV.DSP.Kernels.lean"
target datalayout = "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128"
target triple = "aarch64-unknown-linux-gnu"

; --- LeanNative Runtime Intrinsics & C ABI Entrypoints ---
declare i1 @llvm.expect.i1(i1, i1) #2
declare <16 x i8> @llvm.aarch64.neon.pmull64(i64, i64) #2
declare <2 x i64> @llvm.aarch64.crypto.eor3u.v2i64(<2 x i64>, <2 x i64>, <2 x i64>) #2
declare { i256, i1 } @llvm.uadd.with.overflow.i256(i256, i256) #2
declare { i256, i1 } @llvm.usub.with.overflow.i256(i256, i256) #2
declare { i256, i1 } @llvm.umul.with.overflow.i256(i256, i256) #2
declare i256 @llvm.ctlz.i256(i256, i1 immarg) #2
declare void @llvm.trap()
declare void @lean_native_evm_sload(ptr, ptr, ptr)
declare void @lean_native_evm_sstore(ptr, ptr, ptr)
declare i64 @lean_native_trm_matryoshka_parity_u64(i64)
declare noalias ptr @malloc(i64 noundef)
declare void @free(ptr noundef)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)

define weak_odr dso_local void @lean_native_inc(ptr %obj, i64 %count) #0 {
entry:
  %is_null = icmp eq ptr %obj, null
  br i1 %is_null, label %done, label %check
check:
  %p_int = ptrtoint ptr %obj to i64
  %tag = and i64 %p_int, 1
  %is_scalar = icmp ne i64 %tag, 0
  br i1 %is_scalar, label %done, label %upd
upd:
  %rc = load i32, ptr %obj, align 4
  %is_pos = icmp sgt i32 %rc, 0
  br i1 %is_pos, label %do_inc, label %done
do_inc:
  %c32 = trunc i64 %count to i32
  %rc_next = add nsw i32 %rc, %c32
  store i32 %rc_next, ptr %obj, align 4
  br label %done
done:
  ret void
}

define weak_odr dso_local void @lean_native_dec(ptr %obj, i64 %count) #0 {
entry:
  %is_null = icmp eq ptr %obj, null
  br i1 %is_null, label %done, label %check
check:
  %p_int = ptrtoint ptr %obj to i64
  %tag = and i64 %p_int, 1
  %is_scalar = icmp ne i64 %tag, 0
  br i1 %is_scalar, label %done, label %upd
upd:
  %rc = load i32, ptr %obj, align 4
  %is_pos = icmp sgt i32 %rc, 0
  br i1 %is_pos, label %do_dec, label %done
do_dec:
  %c32 = trunc i64 %count to i32
  %rc_next = sub nsw i32 %rc, %c32
  store i32 %rc_next, ptr %obj, align 4
  br label %done
done:
  ret void
}

define weak_odr dso_local ptr @lean_native_box_u64(i64 %val) #0 {
entry:
  %sh = shl i64 %val, 1
  %tagged = or i64 %sh, 1
  %p = inttoptr i64 %tagged to ptr
  ret ptr %p
}

define weak_odr dso_local i64 @lean_native_unbox_u64(ptr %boxed) #0 {
entry:
  %i = ptrtoint ptr %boxed to i64
  %v = lshr i64 %i, 1
  ret i64 %v
}

define weak_odr dso_local ptr @lean_native_ensure_exclusive(ptr %arr) #0 {
entry:
  %is_null = icmp eq ptr %arr, null
  br i1 %is_null, label %ret_same, label %chk_rc
chk_rc:
  %rc = load i32, ptr %arr, align 4
  %is_excl = icmp eq i32 %rc, 1
  %exp = call i1 @llvm.expect.i1(i1 %is_excl, i1 true)
  br i1 %exp, label %ret_same, label %clone
ret_same:
  ret ptr %arr
clone:
  %sz_ptr = getelementptr inbounds i64, ptr %arr, i64 1
  %sz = load i64, ptr %sz_ptr, align 8
  %bytes_data = shl i64 %sz, 3
  %total_bytes = add i64 %bytes_data, 24
  %new_arr = call noalias ptr @malloc(i64 %total_bytes)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %new_arr, ptr align 8 %arr, i64 %total_bytes, i1 false)
  store i32 1, ptr %new_arr, align 4
  %gt1 = icmp sgt i32 %rc, 1
  br i1 %gt1, label %dec_old, label %done_clone
dec_old:
  %rc_dec = sub nsw i32 %rc, 1
  store i32 %rc_dec, ptr %arr, align 4
  br label %done_clone
done_clone:
  ret ptr %new_arr
}

define weak_odr dso_local void @lean_native_cpu_saxpy_u64(ptr noalias %out, ptr noalias %x, ptr noalias %y, i64 %alpha, i64 %n) #0 {
entry:
  %cmp0 = icmp eq i64 %n, 0
  br i1 %cmp0, label %exit, label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i_next, %loop ]
  %px = getelementptr inbounds i64, ptr %x, i64 %i
  %py = getelementptr inbounds i64, ptr %y, i64 %i
  %po = getelementptr inbounds i64, ptr %out, i64 %i
  %vx = load i64, ptr %px, align 8
  %vy = load i64, ptr %py, align 8
  %prod = mul i64 %vx, %alpha
  %res = add i64 %prod, %vy
  store i64 %res, ptr %po, align 8
  %i_next = add nuw nsw i64 %i, 1
  %done = icmp eq i64 %i_next, %n
  br i1 %done, label %exit, label %loop, !llvm.loop !0
exit:
  ret void
}

define weak_odr dso_local void @lean_native_cpu_map_scale_add_u64(ptr noalias %out, ptr noalias %in0, i64 %scale, i64 %bias, i64 %n) #0 {
entry:
  %cmp0 = icmp eq i64 %n, 0
  br i1 %cmp0, label %exit, label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i_next, %loop ]
  %pi = getelementptr inbounds i64, ptr %in0, i64 %i
  %po = getelementptr inbounds i64, ptr %out, i64 %i
  %vi = load i64, ptr %pi, align 8
  %prod = mul i64 %vi, %scale
  %res = add i64 %prod, %bias
  store i64 %res, ptr %po, align 8
  %i_next = add nuw nsw i64 %i, 1
  %done = icmp eq i64 %i_next, %n
  br i1 %done, label %exit, label %loop, !llvm.loop !0
exit:
  ret void
}

define weak_odr dso_local void @lean_native_cpu_zip_add_u64(ptr noalias %out, ptr noalias %in0, ptr noalias %in1, i64 %n) #0 {
entry:
  %cmp0 = icmp eq i64 %n, 0
  br i1 %cmp0, label %exit, label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i_next, %loop ]
  %p0 = getelementptr inbounds i64, ptr %in0, i64 %i
  %p1 = getelementptr inbounds i64, ptr %in1, i64 %i
  %po = getelementptr inbounds i64, ptr %out, i64 %i
  %v0 = load i64, ptr %p0, align 8
  %v1 = load i64, ptr %p1, align 8
  %res = add i64 %v0, %v1
  store i64 %res, ptr %po, align 8
  %i_next = add nuw nsw i64 %i, 1
  %done = icmp eq i64 %i_next, %n
  br i1 %done, label %exit, label %loop, !llvm.loop !0
exit:
  ret void
}

define weak_odr dso_local void @lean_native_cpu_xor_assign_u64(ptr noalias %dst, ptr noalias %src, i64 %n) #0 {
entry:
  %cmp0 = icmp eq i64 %n, 0
  br i1 %cmp0, label %exit, label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i_next, %loop ]
  %pd = getelementptr inbounds i64, ptr %dst, i64 %i
  %ps = getelementptr inbounds i64, ptr %src, i64 %i
  %vd = load i64, ptr %pd, align 8
  %vs = load i64, ptr %ps, align 8
  %vx = xor i64 %vd, %vs
  store i64 %vx, ptr %pd, align 8
  %i_next = add nuw nsw i64 %i, 1
  %done = icmp eq i64 %i_next, %n
  br i1 %done, label %exit, label %loop, !llvm.loop !0
exit:
  ret void
}

define weak_odr dso_local void @lean_native_swscale_down2x2_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH) #0 {
entry:
  %cw = icmp eq i64 %dstW, 0
  %ch = icmp eq i64 %dstH, 0
  %empty = or i1 %cw, %ch
  br i1 %empty, label %exit, label %row.body
row.body:
  %dy = phi i64 [ 0, %entry ], [ %dy.next, %row.latch ]
  %sy0 = shl i64 %dy, 1
  %sy1 = or i64 %sy0, 1
  %r0 = mul i64 %sy0, %srcStride
  %r1 = mul i64 %sy1, %srcStride
  %drow = mul i64 %dy, %dstW
  br label %col.body
col.body:
  %dx = phi i64 [ 0, %row.body ], [ %dx.next, %col.body ]
  %sx0 = shl i64 %dx, 1
  %sx1 = or i64 %sx0, 1
  %i00 = add i64 %r0, %sx0
  %i01 = add i64 %r0, %sx1
  %i10 = add i64 %r1, %sx0
  %i11 = add i64 %r1, %sx1
  %p00 = getelementptr i8, ptr %src, i64 %i00
  %p01 = getelementptr i8, ptr %src, i64 %i01
  %p10 = getelementptr i8, ptr %src, i64 %i10
  %p11 = getelementptr i8, ptr %src, i64 %i11
  %b00 = load i8, ptr %p00, align 1
  %b01 = load i8, ptr %p01, align 1
  %b10 = load i8, ptr %p10, align 1
  %b11 = load i8, ptr %p11, align 1
  %v00 = zext i8 %b00 to i64
  %v01 = zext i8 %b01 to i64
  %v10 = zext i8 %b10 to i64
  %v11 = zext i8 %b11 to i64
  %s0 = add i64 %v00, %v01
  %s1 = add i64 %v10, %v11
  %sum4 = add i64 %s0, %s1
  %avg64 = call i64 @lnir_px_down2x2(i64 %sum4)
  %out8 = trunc i64 %avg64 to i8
  %di = add i64 %drow, %dx
  %dp = getelementptr i8, ptr %dst, i64 %di
  store i8 %out8, ptr %dp, align 1
  %dx.next = add i64 %dx, 1
  %cdone = icmp eq i64 %dx.next, %dstW
  br i1 %cdone, label %row.latch, label %col.body
row.latch:
  %dy.next = add i64 %dy, 1
  %rdone = icmp eq i64 %dy.next, %dstH
  br i1 %rdone, label %exit, label %row.body
exit:
  ret void
}

define weak_odr dso_local void @lean_native_swscale_down2x2_fused_eq_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH, i64 noundef %contrastQ8_64, i64 noundef %brightness64) #0 {
entry:
  %cw = icmp eq i64 %dstW, 0
  %ch = icmp eq i64 %dstH, 0
  %empty = or i1 %cw, %ch
  br i1 %empty, label %exit, label %check.ident
check.ident:
  %c32 = trunc i64 %contrastQ8_64 to i32
  %b32 = trunc i64 %brightness64 to i32
  %is256 = icmp eq i32 %c32, 256
  %is0 = icmp eq i32 %b32, 0
  %ident = and i1 %is256, %is0
  br i1 %ident, label %fast.ident, label %row.body
fast.ident:
  call void @lean_native_swscale_down2x2_u8(ptr %dst, ptr %src, i64 %srcStride, i64 %dstW, i64 %dstH)
  ret void
row.body:
  %dy = phi i64 [ 0, %check.ident ], [ %dy.next, %row.latch ]
  %sy0 = shl i64 %dy, 1
  %sy1 = or i64 %sy0, 1
  %r0 = mul i64 %sy0, %srcStride
  %r1 = mul i64 %sy1, %srcStride
  %drow = mul i64 %dy, %dstW
  br label %col.body
col.body:
  %dx = phi i64 [ 0, %row.body ], [ %dx.next, %col.body ]
  %sx0 = shl i64 %dx, 1
  %sx1 = or i64 %sx0, 1
  %i00 = add i64 %r0, %sx0
  %i01 = add i64 %r0, %sx1
  %i10 = add i64 %r1, %sx0
  %i11 = add i64 %r1, %sx1
  %p00 = getelementptr i8, ptr %src, i64 %i00
  %p01 = getelementptr i8, ptr %src, i64 %i01
  %p10 = getelementptr i8, ptr %src, i64 %i10
  %p11 = getelementptr i8, ptr %src, i64 %i11
  %b00 = load i8, ptr %p00, align 1
  %b01 = load i8, ptr %p01, align 1
  %b10 = load i8, ptr %p10, align 1
  %b11 = load i8, ptr %p11, align 1
  %v00 = zext i8 %b00 to i64
  %v01 = zext i8 %b01 to i64
  %v10 = zext i8 %b10 to i64
  %v11 = zext i8 %b11 to i64
  %s0 = add i64 %v00, %v01
  %s1 = add i64 %v10, %v11
  %sum4 = add i64 %s0, %s1
  %res64 = call i64 @lnir_px_down2x2_fused_eq_u8(i64 %sum4, i64 %contrastQ8_64, i64 %brightness64)
  %out8 = trunc i64 %res64 to i8
  %di = add i64 %drow, %dx
  %dp = getelementptr i8, ptr %dst, i64 %di
  store i8 %out8, ptr %dp, align 1
  %dx.next = add i64 %dx, 1
  %cdone = icmp eq i64 %dx.next, %dstW
  br i1 %cdone, label %row.latch, label %col.body
row.latch:
  %dy.next = add i64 %dy, 1
  %rdone = icmp eq i64 %dy.next, %dstH
  br i1 %rdone, label %exit, label %row.body
exit:
  ret void
}

define weak_odr dso_local void @lean_native_swscale_down3x3_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcW, i64 noundef %dstW, i64 noundef %dstH) #0 {
entry:
  %cw = icmp eq i64 %dstW, 0
  %ch = icmp eq i64 %dstH, 0
  %empty = or i1 %cw, %ch
  br i1 %empty, label %exit, label %row.body
row.body:
  %dy = phi i64 [ 0, %entry ], [ %dy.next, %row.latch ]
  %sy0 = mul i64 %dy, 3
  %sy1 = add i64 %sy0, 1
  %sy2 = add i64 %sy0, 2
  %r0 = mul i64 %sy0, %srcW
  %r1 = mul i64 %sy1, %srcW
  %r2 = mul i64 %sy2, %srcW
  %drow = mul i64 %dy, %dstW
  br label %col.body
col.body:
  %dx = phi i64 [ 0, %row.body ], [ %dx.next, %col.body ]
  %sx0 = mul i64 %dx, 3
  %sx1 = add i64 %sx0, 1
  %sx2 = add i64 %sx0, 2
  %i00 = add i64 %r0, %sx0
  %i01 = add i64 %r0, %sx1
  %i02 = add i64 %r0, %sx2
  %i10 = add i64 %r1, %sx0
  %i11 = add i64 %r1, %sx1
  %i12 = add i64 %r1, %sx2
  %i20 = add i64 %r2, %sx0
  %i21 = add i64 %r2, %sx1
  %i22 = add i64 %r2, %sx2
  %p00 = getelementptr i8, ptr %src, i64 %i00
  %p01 = getelementptr i8, ptr %src, i64 %i01
  %p02 = getelementptr i8, ptr %src, i64 %i02
  %p10 = getelementptr i8, ptr %src, i64 %i10
  %p11 = getelementptr i8, ptr %src, i64 %i11
  %p12 = getelementptr i8, ptr %src, i64 %i12
  %p20 = getelementptr i8, ptr %src, i64 %i20
  %p21 = getelementptr i8, ptr %src, i64 %i21
  %p22 = getelementptr i8, ptr %src, i64 %i22
  %b00 = load i8, ptr %p00, align 1
  %b01 = load i8, ptr %p01, align 1
  %b02 = load i8, ptr %p02, align 1
  %b10 = load i8, ptr %p10, align 1
  %b11 = load i8, ptr %p11, align 1
  %b12 = load i8, ptr %p12, align 1
  %b20 = load i8, ptr %p20, align 1
  %b21 = load i8, ptr %p21, align 1
  %b22 = load i8, ptr %p22, align 1
  %v00 = zext i8 %b00 to i64
  %v01 = zext i8 %b01 to i64
  %v02 = zext i8 %b02 to i64
  %v10 = zext i8 %b10 to i64
  %v11 = zext i8 %b11 to i64
  %v12 = zext i8 %b12 to i64
  %v20 = zext i8 %b20 to i64
  %v21 = zext i8 %b21 to i64
  %v22 = zext i8 %b22 to i64
  %s0a = add i64 %v00, %v01
  %s0 = add i64 %s0a, %v02
  %s1a = add i64 %v10, %v11
  %s1 = add i64 %s1a, %v12
  %s2a = add i64 %v20, %v21
  %s2 = add i64 %s2a, %v22
  %s01 = add i64 %s0, %s1
  %sum9 = add i64 %s01, %s2
  %avg64 = call i64 @lnir_px_down3x3_u8(i64 %sum9)
  %out8 = trunc i64 %avg64 to i8
  %di = add i64 %drow, %dx
  %dp = getelementptr i8, ptr %dst, i64 %di
  store i8 %out8, ptr %dp, align 1
  %dx.next = add i64 %dx, 1
  %cdone = icmp eq i64 %dx.next, %dstW
  br i1 %cdone, label %row.latch, label %col.body
row.latch:
  %dy.next = add i64 %dy, 1
  %rdone = icmp eq i64 %dy.next, %dstH
  br i1 %rdone, label %exit, label %row.body
exit:
  ret void
}

define weak_odr dso_local void @lean_native_swscale_down3to2_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %srcW, i64 noundef %dstW, i64 noundef %dstH) #0 {
entry:
  %cw = icmp eq i64 %dstW, 0
  %ch = icmp eq i64 %dstH, 0
  %empty = or i1 %cw, %ch
  br i1 %empty, label %exit, label %row.body
row.body:
  %dy = phi i64 [ 0, %entry ], [ %dy.next, %row.latch ]
  %dyh = lshr i64 %dy, 1
  %syb = mul i64 %dyh, 3
  %oddY = and i64 %dy, 1
  %syA = add i64 %syb, %oddY
  %syB = add i64 %syA, 1
  %rA = mul i64 %syA, %srcW
  %rB = mul i64 %syB, %srcW
  %drow = mul i64 %dy, %dstW
  br label %col.body
col.body:
  %dx = phi i64 [ 0, %row.body ], [ %dx.next, %col.body ]
  %dxh = lshr i64 %dx, 1
  %sxb = mul i64 %dxh, 3
  %oddX = and i64 %dx, 1
  %sxA = add i64 %sxb, %oddX
  %sxB = add i64 %sxA, 1
  %i00 = add i64 %rA, %sxA
  %i01 = add i64 %rA, %sxB
  %i10 = add i64 %rB, %sxA
  %i11 = add i64 %rB, %sxB
  %p00 = getelementptr i8, ptr %src, i64 %i00
  %p01 = getelementptr i8, ptr %src, i64 %i01
  %p10 = getelementptr i8, ptr %src, i64 %i10
  %p11 = getelementptr i8, ptr %src, i64 %i11
  %b00 = load i8, ptr %p00, align 1
  %b01 = load i8, ptr %p01, align 1
  %b10 = load i8, ptr %p10, align 1
  %b11 = load i8, ptr %p11, align 1
  %v00 = zext i8 %b00 to i64
  %v01 = zext i8 %b01 to i64
  %v10 = zext i8 %b10 to i64
  %v11 = zext i8 %b11 to i64
  %avg64 = call i64 @lnir_px_down3to2_u8(i64 %v00, i64 %v01, i64 %v10, i64 %v11, i64 %oddX, i64 %oddY)
  %out8 = trunc i64 %avg64 to i8
  %di = add i64 %drow, %dx
  %dp = getelementptr i8, ptr %dst, i64 %di
  store i8 %out8, ptr %dp, align 1
  %dx.next = add i64 %dx, 1
  %cdone = icmp eq i64 %dx.next, %dstW
  br i1 %cdone, label %row.latch, label %col.body
row.latch:
  %dy.next = add i64 %dy, 1
  %rdone = icmp eq i64 %dy.next, %dstH
  br i1 %rdone, label %exit, label %row.body
exit:
  ret void
}

define weak_odr dso_local void @lean_native_av1_cdef_filter_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %w, i64 noundef %h, i64 noundef %priStr64, i64 noundef %damping64) #0 {
entry:
  %total = mul i64 %w, %h
  %has.bytes = icmp ugt i64 %total, 0
  br i1 %has.bytes, label %copy.init, label %exit
copy.init:
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %total, i1 false)
  %wlt = icmp ult i64 %w, 3
  %hlt = icmp ult i64 %h, 3
  %pri32 = trunc i64 %priStr64 to i32
  %ple0 = icmp sle i32 %pri32, 0
  %sk0 = or i1 %wlt, %hlt
  %skip = or i1 %sk0, %ple0
  br i1 %skip, label %exit, label %outer.ph
outer.ph:
  %hlim = sub i64 %h, 1
  %wlim = sub i64 %w, 1
  br label %row.body
row.body:
  %r = phi i64 [ 1, %outer.ph ], [ %r.next, %row.latch ]
  %rm1 = sub i64 %r, 1
  %rp1 = add i64 %r, 1
  %roff = mul i64 %r, %w
  %uoff = mul i64 %rm1, %w
  %doff = mul i64 %rp1, %w
  br label %col.body
col.body:
  %c = phi i64 [ 1, %row.body ], [ %c.next, %col.body ]
  %cm1 = sub i64 %c, 1
  %cp1 = add i64 %c, 1
  %ic = add i64 %roff, %c
  %in0 = add i64 %roff, %cm1
  %in1 = add i64 %roff, %cp1
  %in2 = add i64 %uoff, %c
  %in3 = add i64 %doff, %c
  %pc = getelementptr i8, ptr %src, i64 %ic
  %pn0 = getelementptr i8, ptr %src, i64 %in0
  %pn1 = getelementptr i8, ptr %src, i64 %in1
  %pn2 = getelementptr i8, ptr %src, i64 %in2
  %pn3 = getelementptr i8, ptr %src, i64 %in3
  %bc = load i8, ptr %pc, align 1
  %bn0 = load i8, ptr %pn0, align 1
  %bn1 = load i8, ptr %pn1, align 1
  %bn2 = load i8, ptr %pn2, align 1
  %bn3 = load i8, ptr %pn3, align 1
  %vc = zext i8 %bc to i64
  %vn0 = zext i8 %bn0 to i64
  %vn1 = zext i8 %bn1 to i64
  %vn2 = zext i8 %bn2 to i64
  %vn3 = zext i8 %bn3 to i64
  %t0 = call i64 @lnir_px_av1_cdef_tap(i64 %vn0, i64 %vc, i64 %priStr64, i64 %damping64)
  %t1 = call i64 @lnir_px_av1_cdef_tap(i64 %vn1, i64 %vc, i64 %priStr64, i64 %damping64)
  %t2 = call i64 @lnir_px_av1_cdef_tap(i64 %vn2, i64 %vc, i64 %priStr64, i64 %damping64)
  %t3 = call i64 @lnir_px_av1_cdef_tap(i64 %vn3, i64 %vc, i64 %priStr64, i64 %damping64)
  %out64 = call i64 @lnir_px_av1_cdef_filter4_u8(i64 %vc, i64 %t0, i64 %t1, i64 %t2, i64 %t3)
  %out8 = trunc i64 %out64 to i8
  %dp = getelementptr i8, ptr %dst, i64 %ic
  store i8 %out8, ptr %dp, align 1
  %c.next = add i64 %c, 1
  %cdone = icmp eq i64 %c.next, %wlim
  br i1 %cdone, label %row.latch, label %col.body
row.latch:
  %r.next = add i64 %r, 1
  %rdone = icmp eq i64 %r.next, %hlim
  br i1 %rdone, label %exit, label %row.body
exit:
  ret void
}

define weak_odr dso_local void @lean_native_stencil2d_box3x3_u8(ptr noalias noundef %dst, ptr noalias noundef %src, i64 noundef %w, i64 noundef %h) #0 {
entry:
  %total = mul i64 %w, %h
  %has.bytes = icmp ugt i64 %total, 0
  br i1 %has.bytes, label %copy.init, label %exit
copy.init:
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %total, i1 false)
  %wlt = icmp ult i64 %w, 3
  %hlt = icmp ult i64 %h, 3
  %skip = or i1 %wlt, %hlt
  br i1 %skip, label %exit, label %outer.ph
outer.ph:
  %hlim = sub i64 %h, 1
  %wlim = sub i64 %w, 1
  br label %row.body
row.body:
  %r = phi i64 [ 1, %outer.ph ], [ %r.next, %row.latch ]
  %rm1 = sub i64 %r, 1
  %rp1 = add i64 %r, 1
  %uoff = mul i64 %rm1, %w
  %roff = mul i64 %r, %w
  %doff = mul i64 %rp1, %w
  br label %col.body
col.body:
  %c = phi i64 [ 1, %row.body ], [ %c.next, %col.body ]
  %cm1 = sub i64 %c, 1
  %cp1 = add i64 %c, 1
  %i00 = add i64 %uoff, %cm1
  %i01 = add i64 %uoff, %c
  %i02 = add i64 %uoff, %cp1
  %i10 = add i64 %roff, %cm1
  %i11 = add i64 %roff, %c
  %i12 = add i64 %roff, %cp1
  %i20 = add i64 %doff, %cm1
  %i21 = add i64 %doff, %c
  %i22 = add i64 %doff, %cp1
  %p00 = getelementptr i8, ptr %src, i64 %i00
  %p01 = getelementptr i8, ptr %src, i64 %i01
  %p02 = getelementptr i8, ptr %src, i64 %i02
  %p10 = getelementptr i8, ptr %src, i64 %i10
  %p11 = getelementptr i8, ptr %src, i64 %i11
  %p12 = getelementptr i8, ptr %src, i64 %i12
  %p20 = getelementptr i8, ptr %src, i64 %i20
  %p21 = getelementptr i8, ptr %src, i64 %i21
  %p22 = getelementptr i8, ptr %src, i64 %i22
  %b00 = load i8, ptr %p00, align 1
  %b01 = load i8, ptr %p01, align 1
  %b02 = load i8, ptr %p02, align 1
  %b10 = load i8, ptr %p10, align 1
  %b11 = load i8, ptr %p11, align 1
  %b12 = load i8, ptr %p12, align 1
  %b20 = load i8, ptr %p20, align 1
  %b21 = load i8, ptr %p21, align 1
  %b22 = load i8, ptr %p22, align 1
  %v00 = zext i8 %b00 to i64
  %v01 = zext i8 %b01 to i64
  %v02 = zext i8 %b02 to i64
  %v10 = zext i8 %b10 to i64
  %v11 = zext i8 %b11 to i64
  %v12 = zext i8 %b12 to i64
  %v20 = zext i8 %b20 to i64
  %v21 = zext i8 %b21 to i64
  %v22 = zext i8 %b22 to i64
  %s0a = add i64 %v00, %v01
  %s0 = add i64 %s0a, %v02
  %s1a = add i64 %v10, %v11
  %s1 = add i64 %s1a, %v12
  %s2a = add i64 %v20, %v21
  %s2 = add i64 %s2a, %v22
  %s01 = add i64 %s0, %s1
  %sum9 = add i64 %s01, %s2
  %avg64 = call i64 @lnir_px_down3x3_u8(i64 %sum9)
  %out8 = trunc i64 %avg64 to i8
  %dp = getelementptr i8, ptr %dst, i64 %i11
  store i8 %out8, ptr %dp, align 1
  %c.next = add i64 %c, 1
  %cdone = icmp eq i64 %c.next, %wlim
  br i1 %cdone, label %row.latch, label %col.body
row.latch:
  %r.next = add i64 %r, 1
  %rdone = icmp eq i64 %r.next, %hlim
  br i1 %rdone, label %exit, label %row.body
exit:
  ret void
}

define weak_odr dso_local i64 @lean_native_luma_stats_u8(ptr noalias noundef readonly %src, i64 noundef %nPixels, i64 noundef %step) #0 {
entry:
  %has.px = icmp ugt i64 %nPixels, 0
  %has.st = icmp ugt i64 %step, 0
  %ok = and i1 %has.px, %has.st
  br i1 %ok, label %loop.body, label %exit.zero
loop.body:
  %idx = phi i64 [ 0, %entry ], [ %idx.next, %loop.body ]
  %sum = phi i64 [ 0, %entry ], [ %sum.next, %loop.body ]
  %sumSq = phi i64 [ 0, %entry ], [ %sumSq.next, %loop.body ]
  %cnt = phi i64 [ 0, %entry ], [ %cnt.next, %loop.body ]
  %p = getelementptr i8, ptr %src, i64 %idx
  %b = load i8, ptr %p, align 1
  %v = zext i8 %b to i64
  %v2 = mul i64 %v, %v
  %sum.next = add i64 %sum, %v
  %sumSq.next = add i64 %sumSq, %v2
  %cnt.next = add i64 %cnt, 1
  %idx.next = add i64 %idx, %step
  %rem = sub i64 %nPixels, %idx
  %more = icmp ult i64 %step, %rem
  br i1 %more, label %loop.body, label %compute.out
compute.out:
  %packed = call i64 @lnir_px_luma_stats_pack(i64 %sum.next, i64 %sumSq.next, i64 %cnt.next)
  ret i64 %packed
exit.zero:
  ret i64 0
}

define weak_odr dso_local i64 @lean_native_luma_stats_u16le(ptr noalias noundef readonly %src, i64 noundef %nPixels, i64 noundef %step) #0 {
entry:
  %has.px = icmp ugt i64 %nPixels, 0
  %has.st = icmp ugt i64 %step, 0
  %ok = and i1 %has.px, %has.st
  br i1 %ok, label %loop.body, label %exit.zero
loop.body:
  %idx = phi i64 [ 0, %entry ], [ %idx.next, %loop.body ]
  %sum = phi i64 [ 0, %entry ], [ %sum.next, %loop.body ]
  %sumSq = phi i64 [ 0, %entry ], [ %sumSq.next, %loop.body ]
  %cnt = phi i64 [ 0, %entry ], [ %cnt.next, %loop.body ]
  %p = getelementptr i16, ptr %src, i64 %idx
  %b = load i16, ptr %p, align 1
  %raw = zext i16 %b to i64
  %v = call i64 @lnir_px_u16le_to_u10(i64 %raw)
  %v2 = mul i64 %v, %v
  %sum.next = add i64 %sum, %v
  %sumSq.next = add i64 %sumSq, %v2
  %cnt.next = add i64 %cnt, 1
  %idx.next = add i64 %idx, %step
  %rem = sub i64 %nPixels, %idx
  %more = icmp ult i64 %step, %rem
  br i1 %more, label %loop.body, label %compute.out
compute.out:
  %packed = call i64 @lnir_px_luma_stats_pack(i64 %sum.next, i64 %sumSq.next, i64 %cnt.next)
  ret i64 %packed
exit.zero:
  ret i64 0
}

define weak_odr dso_local void @lean_native_swscale_bilinear_q8_u8(ptr noalias noundef %dst, ptr noalias noundef readonly %src, i64 noundef %srcW, i64 noundef %srcH, i64 noundef %srcStride, i64 noundef %dstW, i64 noundef %dstH) #0 {
entry:
  %sw0 = icmp eq i64 %srcW, 0
  %sh0 = icmp eq i64 %srcH, 0
  %dw0 = icmp eq i64 %dstW, 0
  %dh0 = icmp eq i64 %dstH, 0
  %s0 = or i1 %sw0, %sh0
  %d0 = or i1 %dw0, %dh0
  %empty = or i1 %s0, %d0
  br i1 %empty, label %exit, label %outer.ph
outer.ph:
  %lastX = sub i64 %srcW, 1
  %lastY = sub i64 %srcH, 1
  %sw128 = zext i64 %srcW to i128
  %sh128 = zext i64 %srcH to i128
  %dw128 = zext i64 %dstW to i128
  %dh128 = zext i64 %dstH to i128
  %scaleX = shl i128 %sw128, 8
  %scaleY = shl i128 %sh128, 8
  br label %row.body
row.body:
  %dy = phi i64 [ 0, %outer.ph ], [ %dy.next, %row.latch ]
  %dy128 = zext i64 %dy to i128
  %ny = mul i128 %dy128, %scaleY
  %qy128 = udiv i128 %ny, %dh128
  %qy = trunc i128 %qy128 to i64
  %rawY = lshr i64 %qy, 8
  %yin = icmp ult i64 %rawY, %srcH
  %sy0 = select i1 %yin, i64 %rawY, i64 %lastY
  %yp1 = add i64 %sy0, 1
  %ynin = icmp ult i64 %yp1, %srcH
  %sy1 = select i1 %ynin, i64 %yp1, i64 %lastY
  %fy = and i64 %qy, 255
  %r0 = mul i64 %sy0, %srcStride
  %r1 = mul i64 %sy1, %srcStride
  %drow = mul i64 %dy, %dstW
  br label %col.body
col.body:
  %dx = phi i64 [ 0, %row.body ], [ %dx.next, %col.body ]
  %dx128 = zext i64 %dx to i128
  %nx = mul i128 %dx128, %scaleX
  %qx128 = udiv i128 %nx, %dw128
  %qx = trunc i128 %qx128 to i64
  %rawX = lshr i64 %qx, 8
  %xin = icmp ult i64 %rawX, %srcW
  %sx0 = select i1 %xin, i64 %rawX, i64 %lastX
  %xp1 = add i64 %sx0, 1
  %xnin = icmp ult i64 %xp1, %srcW
  %sx1 = select i1 %xnin, i64 %xp1, i64 %lastX
  %fx = and i64 %qx, 255
  %i00 = add i64 %r0, %sx0
  %i01 = add i64 %r0, %sx1
  %i10 = add i64 %r1, %sx0
  %i11 = add i64 %r1, %sx1
  %p00 = getelementptr i8, ptr %src, i64 %i00
  %p01 = getelementptr i8, ptr %src, i64 %i01
  %p10 = getelementptr i8, ptr %src, i64 %i10
  %p11 = getelementptr i8, ptr %src, i64 %i11
  %b00 = load i8, ptr %p00, align 1
  %b01 = load i8, ptr %p01, align 1
  %b10 = load i8, ptr %p10, align 1
  %b11 = load i8, ptr %p11, align 1
  %v00 = zext i8 %b00 to i64
  %v01 = zext i8 %b01 to i64
  %v10 = zext i8 %b10 to i64
  %v11 = zext i8 %b11 to i64
  %out64 = call i64 @lnir_px_bilinear_q8(i64 %v00, i64 %v01, i64 %v10, i64 %v11, i64 %fx, i64 %fy)
  %out8 = trunc i64 %out64 to i8
  %di = add i64 %drow, %dx
  %dp = getelementptr i8, ptr %dst, i64 %di
  store i8 %out8, ptr %dp, align 1
  %dx.next = add i64 %dx, 1
  %cdone = icmp eq i64 %dx.next, %dstW
  br i1 %cdone, label %row.latch, label %col.body
row.latch:
  %dy.next = add i64 %dy, 1
  %rdone = icmp eq i64 %dy.next, %dstH
  br i1 %rdone, label %exit, label %row.body
exit:
  ret void
}

define weak_odr dso_local void @lean_native_swscale_bilinear_q8_u16le(ptr noalias noundef readonly %src, ptr noalias noundef %dst, i64 noundef %sw, i64 noundef %sh, i64 noundef %dw, i64 noundef %dh) #0 {
entry:
  %sw0 = icmp eq i64 %sw, 0
  %sh0 = icmp eq i64 %sh, 0
  %dw0 = icmp eq i64 %dw, 0
  %dh0 = icmp eq i64 %dh, 0
  %s0 = or i1 %sw0, %sh0
  %d0 = or i1 %dw0, %dh0
  %empty = or i1 %s0, %d0
  br i1 %empty, label %exit, label %check.same
check.same:
  %samew = icmp eq i64 %sw, %dw
  %sameh = icmp eq i64 %sh, %dh
  %same = and i1 %samew, %sameh
  br i1 %same, label %do.copy, label %dispatch
do.copy:
  %pixels = mul i64 %sw, %sh
  %bytes = shl i64 %pixels, 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %bytes, i1 false)
  ret void
dispatch:
  %sw128 = zext i64 %sw to i128
  %sh128 = zext i64 %sh to i128
  %dw128 = zext i64 %dw to i128
  %dh128 = zext i64 %dh to i128
  %w2 = mul i128 %dw128, 2
  %h2 = mul i128 %dh128, 2
  %eqw2 = icmp eq i128 %sw128, %w2
  %eqh2 = icmp eq i128 %sh128, %h2
  %is2 = and i1 %eqw2, %eqh2
  br i1 %is2, label %b2.row, label %check.3
check.3:
  %w3 = mul i128 %dw128, 3
  %h3 = mul i128 %dh128, 3
  %eqw3 = icmp eq i128 %sw128, %w3
  %eqh3 = icmp eq i128 %sh128, %h3
  %is3 = and i1 %eqw3, %eqh3
  br i1 %is3, label %b3.row, label %check.3to2
b2.row:
  %y2 = phi i64 [ 0, %dispatch ], [ %y2.next, %b2.latch ]
  %sy2_0 = shl i64 %y2, 1
  %sy2_1 = or i64 %sy2_0, 1
  %r2_0 = mul i64 %sy2_0, %sw
  %r2_1 = mul i64 %sy2_1, %sw
  %dr2 = mul i64 %y2, %dw
  br label %b2.col
b2.col:
  %x2 = phi i64 [ 0, %b2.row ], [ %x2.next, %b2.col ]
  %sx2_0 = shl i64 %x2, 1
  %sx2_1 = or i64 %sx2_0, 1
  %i2_00 = add i64 %r2_0, %sx2_0
  %i2_01 = add i64 %r2_0, %sx2_1
  %i2_10 = add i64 %r2_1, %sx2_0
  %i2_11 = add i64 %r2_1, %sx2_1
  %p2_00 = getelementptr i16, ptr %src, i64 %i2_00
  %p2_01 = getelementptr i16, ptr %src, i64 %i2_01
  %p2_10 = getelementptr i16, ptr %src, i64 %i2_10
  %p2_11 = getelementptr i16, ptr %src, i64 %i2_11
  %u2_00 = load i16, ptr %p2_00, align 1
  %u2_01 = load i16, ptr %p2_01, align 1
  %u2_10 = load i16, ptr %p2_10, align 1
  %u2_11 = load i16, ptr %p2_11, align 1
  %v2_00 = zext i16 %u2_00 to i64
  %v2_01 = zext i16 %u2_01 to i64
  %v2_10 = zext i16 %u2_10 to i64
  %v2_11 = zext i16 %u2_11 to i64
  %s2_0 = add i64 %v2_00, %v2_01
  %s2_1 = add i64 %v2_10, %v2_11
  %sum2_4 = add i64 %s2_0, %s2_1
  %avg2 = call i64 @lnir_px_down2x2(i64 %sum2_4)
  %out2 = trunc i64 %avg2 to i16
  %di2 = add i64 %dr2, %x2
  %dp2 = getelementptr i16, ptr %dst, i64 %di2
  store i16 %out2, ptr %dp2, align 1
  %x2.next = add i64 %x2, 1
  %c2done = icmp eq i64 %x2.next, %dw
  br i1 %c2done, label %b2.latch, label %b2.col
b2.latch:
  %y2.next = add i64 %y2, 1
  %r2done = icmp eq i64 %y2.next, %dh
  br i1 %r2done, label %exit, label %b2.row
b3.row:
  %y3 = phi i64 [ 0, %check.3 ], [ %y3.next, %b3.latch ]
  %sy3_0 = mul i64 %y3, 3
  %sy3_1 = add i64 %sy3_0, 1
  %sy3_2 = add i64 %sy3_0, 2
  %r3_0 = mul i64 %sy3_0, %sw
  %r3_1 = mul i64 %sy3_1, %sw
  %r3_2 = mul i64 %sy3_2, %sw
  %dr3 = mul i64 %y3, %dw
  br label %b3.col
b3.col:
  %x3 = phi i64 [ 0, %b3.row ], [ %x3.next, %b3.col ]
  %sx3_0 = mul i64 %x3, 3
  %sx3_1 = add i64 %sx3_0, 1
  %sx3_2 = add i64 %sx3_0, 2
  %i3_00 = add i64 %r3_0, %sx3_0
  %i3_01 = add i64 %r3_0, %sx3_1
  %i3_02 = add i64 %r3_0, %sx3_2
  %i3_10 = add i64 %r3_1, %sx3_0
  %i3_11 = add i64 %r3_1, %sx3_1
  %i3_12 = add i64 %r3_1, %sx3_2
  %i3_20 = add i64 %r3_2, %sx3_0
  %i3_21 = add i64 %r3_2, %sx3_1
  %i3_22 = add i64 %r3_2, %sx3_2
  %p3_00 = getelementptr i16, ptr %src, i64 %i3_00
  %p3_01 = getelementptr i16, ptr %src, i64 %i3_01
  %p3_02 = getelementptr i16, ptr %src, i64 %i3_02
  %p3_10 = getelementptr i16, ptr %src, i64 %i3_10
  %p3_11 = getelementptr i16, ptr %src, i64 %i3_11
  %p3_12 = getelementptr i16, ptr %src, i64 %i3_12
  %p3_20 = getelementptr i16, ptr %src, i64 %i3_20
  %p3_21 = getelementptr i16, ptr %src, i64 %i3_21
  %p3_22 = getelementptr i16, ptr %src, i64 %i3_22
  %u3_00 = load i16, ptr %p3_00, align 1
  %u3_01 = load i16, ptr %p3_01, align 1
  %u3_02 = load i16, ptr %p3_02, align 1
  %u3_10 = load i16, ptr %p3_10, align 1
  %u3_11 = load i16, ptr %p3_11, align 1
  %u3_12 = load i16, ptr %p3_12, align 1
  %u3_20 = load i16, ptr %p3_20, align 1
  %u3_21 = load i16, ptr %p3_21, align 1
  %u3_22 = load i16, ptr %p3_22, align 1
  %v3_00 = zext i16 %u3_00 to i64
  %v3_01 = zext i16 %u3_01 to i64
  %v3_02 = zext i16 %u3_02 to i64
  %v3_10 = zext i16 %u3_10 to i64
  %v3_11 = zext i16 %u3_11 to i64
  %v3_12 = zext i16 %u3_12 to i64
  %v3_20 = zext i16 %u3_20 to i64
  %v3_21 = zext i16 %u3_21 to i64
  %v3_22 = zext i16 %u3_22 to i64
  %s3_0a = add i64 %v3_00, %v3_01
  %s3_0 = add i64 %s3_0a, %v3_02
  %s3_1a = add i64 %v3_10, %v3_11
  %s3_1 = add i64 %s3_1a, %v3_12
  %s3_2a = add i64 %v3_20, %v3_21
  %s3_2 = add i64 %s3_2a, %v3_22
  %s3_01 = add i64 %s3_0, %s3_1
  %sum3_9 = add i64 %s3_01, %s3_2
  %avg3 = call i64 @lnir_px_down3x3_u16(i64 %sum3_9)
  %out3 = trunc i64 %avg3 to i16
  %di3 = add i64 %dr3, %x3
  %dp3 = getelementptr i16, ptr %dst, i64 %di3
  store i16 %out3, ptr %dp3, align 1
  %x3.next = add i64 %x3, 1
  %c3done = icmp eq i64 %x3.next, %dw
  br i1 %c3done, label %b3.latch, label %b3.col
b3.latch:
  %y3.next = add i64 %y3, 1
  %r3done = icmp eq i64 %y3.next, %dh
  br i1 %r3done, label %exit, label %b3.row
check.3to2:
  %sw2 = shl i128 %sw128, 1
  %sh2 = shl i128 %sh128, 1
  %rw = icmp eq i128 %sw2, %w3
  %rh = icmp eq i128 %sh2, %h3
  %mw = icmp uge i64 %sw, 3
  %mh = icmp uge i64 %sh, 3
  %r32 = and i1 %rw, %rh
  %m32 = and i1 %mw, %mh
  %is3to2 = and i1 %r32, %m32
  br i1 %is3to2, label %b32.row, label %q.setup
b32.row:
  %y32 = phi i64 [ 0, %check.3to2 ], [ %y32.next, %b32.latch ]
  %yh = lshr i64 %y32, 1
  %sy32_0 = add i64 %y32, %yh
  %yp = and i64 %y32, 1
  %sy32_1 = add i64 %sy32_0, %yp
  %r32_0 = mul i64 %sy32_0, %sw
  %r32_1 = mul i64 %sy32_1, %sw
  %dr32 = mul i64 %y32, %dw
  br label %b32.col
b32.col:
  %x32 = phi i64 [ 0, %b32.row ], [ %x32.next, %b32.col ]
  %xh = lshr i64 %x32, 1
  %sx32_0 = add i64 %x32, %xh
  %xp = and i64 %x32, 1
  %sx32_1 = add i64 %sx32_0, %xp
  %i32_00 = add i64 %r32_0, %sx32_0
  %i32_01 = add i64 %r32_0, %sx32_1
  %i32_10 = add i64 %r32_1, %sx32_0
  %i32_11 = add i64 %r32_1, %sx32_1
  %p32_00 = getelementptr i16, ptr %src, i64 %i32_00
  %p32_01 = getelementptr i16, ptr %src, i64 %i32_01
  %p32_10 = getelementptr i16, ptr %src, i64 %i32_10
  %p32_11 = getelementptr i16, ptr %src, i64 %i32_11
  %u32_00 = load i16, ptr %p32_00, align 1
  %u32_01 = load i16, ptr %p32_01, align 1
  %u32_10 = load i16, ptr %p32_10, align 1
  %u32_11 = load i16, ptr %p32_11, align 1
  %v32_00 = zext i16 %u32_00 to i64
  %v32_01 = zext i16 %u32_01 to i64
  %v32_10 = zext i16 %u32_10 to i64
  %v32_11 = zext i16 %u32_11 to i64
  %colA = add i64 %v32_00, %v32_10
  %colB = add i64 %v32_01, %v32_11
  %avg32 = call i64 @lnir_px_down3to2_u16_clamp10(i64 %colA, i64 %colB)
  %out32 = trunc i64 %avg32 to i16
  %di32 = add i64 %dr32, %x32
  %dp32 = getelementptr i16, ptr %dst, i64 %di32
  store i16 %out32, ptr %dp32, align 1
  %x32.next = add i64 %x32, 1
  %c32done = icmp eq i64 %x32.next, %dw
  br i1 %c32done, label %b32.latch, label %b32.col
b32.latch:
  %y32.next = add i64 %y32, 1
  %r32done = icmp eq i64 %y32.next, %dh
  br i1 %r32done, label %exit, label %b32.row
q.setup:
  %lastX = sub i64 %sw, 1
  %lastY = sub i64 %sh, 1
  %scaleX = shl i128 %sw128, 8
  %scaleY = shl i128 %sh128, 8
  br label %q.row
q.row:
  %qy_idx = phi i64 [ 0, %q.setup ], [ %qy.next, %q.latch ]
  %qy128_i = zext i64 %qy_idx to i128
  %qny = mul i128 %qy128_i, %scaleY
  %qqy128 = udiv i128 %qny, %dh128
  %qqy = trunc i128 %qqy128 to i64
  %qrawY = lshr i64 %qqy, 8
  %qyin = icmp ult i64 %qrawY, %sh
  %qsy0 = select i1 %qyin, i64 %qrawY, i64 %lastY
  %qyp1 = add i64 %qsy0, 1
  %qynin = icmp ult i64 %qyp1, %sh
  %qsy1 = select i1 %qynin, i64 %qyp1, i64 %lastY
  %qfy = and i64 %qqy, 255
  %qr0 = mul i64 %qsy0, %sw
  %qr1 = mul i64 %qsy1, %sw
  %qdr = mul i64 %qy_idx, %dw
  br label %q.col
q.col:
  %qx_idx = phi i64 [ 0, %q.row ], [ %qx.next, %q.col ]
  %qx128_i = zext i64 %qx_idx to i128
  %qnx = mul i128 %qx128_i, %scaleX
  %qqx128 = udiv i128 %qnx, %dw128
  %qqx = trunc i128 %qqx128 to i64
  %qrawX = lshr i64 %qqx, 8
  %qxin = icmp ult i64 %qrawX, %sw
  %qsx0 = select i1 %qxin, i64 %qrawX, i64 %lastX
  %qxp1 = add i64 %qsx0, 1
  %qxnin = icmp ult i64 %qxp1, %sw
  %qsx1 = select i1 %qxnin, i64 %qxp1, i64 %lastX
  %qfx = and i64 %qqx, 255
  %qi00 = add i64 %qr0, %qsx0
  %qi01 = add i64 %qr0, %qsx1
  %qi10 = add i64 %qr1, %qsx0
  %qi11 = add i64 %qr1, %qsx1
  %qp00 = getelementptr i16, ptr %src, i64 %qi00
  %qp01 = getelementptr i16, ptr %src, i64 %qi01
  %qp10 = getelementptr i16, ptr %src, i64 %qi10
  %qp11 = getelementptr i16, ptr %src, i64 %qi11
  %qu00 = load i16, ptr %qp00, align 1
  %qu01 = load i16, ptr %qp01, align 1
  %qu10 = load i16, ptr %qp10, align 1
  %qu11 = load i16, ptr %qp11, align 1
  %qv00 = zext i16 %qu00 to i64
  %qv01 = zext i16 %qu01 to i64
  %qv10 = zext i16 %qu10 to i64
  %qv11 = zext i16 %qu11 to i64
  %qres = call i64 @lnir_px_bilinear_q8_clamp10(i64 %qv00, i64 %qv01, i64 %qv10, i64 %qv11, i64 %qfx, i64 %qfy)
  %qout = trunc i64 %qres to i16
  %qdi = add i64 %qdr, %qx_idx
  %qdp = getelementptr i16, ptr %dst, i64 %qdi
  store i16 %qout, ptr %qdp, align 1
  %qx.next = add i64 %qx_idx, 1
  %qcdone = icmp eq i64 %qx.next, %dw
  br i1 %qcdone, label %q.latch, label %q.col
q.latch:
  %qy.next = add i64 %qy_idx, 1
  %qrdone = icmp eq i64 %qy.next, %dh
  br i1 %qrdone, label %exit, label %q.row
exit:
  ret void
}

define weak_odr dso_local void @lean_native_extract_u16le_msb8(ptr noalias noundef readonly %src, ptr noalias noundef %dst, i64 noundef %n) #0 {
entry:
  %has = icmp ugt i64 %n, 0
  br i1 %has, label %loop.body, label %exit
loop.body:
  %i = phi i64 [ 0, %entry ], [ %i.next, %loop.body ]
  %sp = getelementptr i16, ptr %src, i64 %i
  %raw16 = load i16, ptr %sp, align 1
  %raw64 = zext i16 %raw16 to i64
  %msb64 = call i64 @lnir_px_extract_u16le_msb8(i64 %raw64)
  %msb8 = trunc i64 %msb64 to i8
  %dp = getelementptr i8, ptr %dst, i64 %i
  store i8 %msb8, ptr %dp, align 1
  %i.next = add i64 %i, 1
  %done = icmp eq i64 %i.next, %n
  br i1 %done, label %exit, label %loop.body
exit:
  ret void
}

define weak_odr dso_local void @lean_native_apply_filters_yuv420p_u8(ptr noundef %src, ptr noundef %dst, i64 noundef %y_len, i64 noundef %uv_len, i64 noundef %flags) #0 {
entry:
  %yf = and i64 %flags, 2
  %cf = and i64 %flags, 1
  %tonemap = icmp ne i64 %yf, 0
  %csc = icmp ne i64 %cf, 0
  %same.ptr = icmp eq ptr %src, %dst
  %su = getelementptr i8, ptr %src, i64 %y_len
  %sv = getelementptr i8, ptr %su, i64 %uv_len
  %du = getelementptr i8, ptr %dst, i64 %y_len
  %dv = getelementptr i8, ptr %du, i64 %uv_len
  br i1 %tonemap, label %y.check, label %y.pass
y.pass:
  br i1 %same.ptr, label %c.dispatch, label %y.copycheck
y.copycheck:
  %y.pos = icmp ugt i64 %y_len, 0
  br i1 %y.pos, label %y.copy, label %c.dispatch
y.copy:
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %dst, ptr align 1 %src, i64 %y_len, i1 false)
  br label %c.dispatch
y.check:
  %yi = phi i64 [ 0, %entry ], [ %yi.next, %y.body ]
  %ymore = icmp ult i64 %yi, %y_len
  br i1 %ymore, label %y.body, label %c.dispatch
y.body:
  %ysp = getelementptr i8, ptr %src, i64 %yi
  %ydp = getelementptr i8, ptr %dst, i64 %yi
  %yb = load i8, ptr %ysp, align 1
  %y64 = zext i8 %yb to i64
  %ycl = call i64 @lnir_px_y_studio_clamp_u8(i64 %y64)
  %yout = trunc i64 %ycl to i8
  store i8 %yout, ptr %ydp, align 1
  %yi.next = add i64 %yi, 1
  br label %y.check
c.dispatch:
  br i1 %csc, label %c.check, label %c.pass
c.pass:
  br i1 %same.ptr, label %done, label %c.copycheck
c.copycheck:
  %uv2.len = shl i64 %uv_len, 1
  %uv.pos = icmp ugt i64 %uv2.len, 0
  br i1 %uv.pos, label %c.copy, label %done
c.copy:
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %du, ptr align 1 %su, i64 %uv2.len, i1 false)
  br label %done
c.check:
  %ci = phi i64 [ 0, %c.dispatch ], [ %ci.next, %c.body ]
  %cmore = icmp ult i64 %ci, %uv_len
  br i1 %cmore, label %c.body, label %done
c.body:
  %usp = getelementptr i8, ptr %su, i64 %ci
  %vsp = getelementptr i8, ptr %sv, i64 %ci
  %udp = getelementptr i8, ptr %du, i64 %ci
  %vdp = getelementptr i8, ptr %dv, i64 %ci
  %ub = load i8, ptr %usp, align 1
  %vb = load i8, ptr %vsp, align 1
  %u64 = zext i8 %ub to i64
  %v64 = zext i8 %vb to i64
  %uvp = call i64 @lnir_px_bt2020_to_bt709_uv_u8(i64 %u64, i64 %v64)
  %uout = trunc i64 %uvp to i8
  %vhi = lshr i64 %uvp, 8
  %vout = trunc i64 %vhi to i8
  store i8 %uout, ptr %udp, align 1
  store i8 %vout, ptr %vdp, align 1
  %ci.next = add i64 %ci, 1
  br label %c.check
done:
  ret void
}

define weak_odr dso_local void @lean_native_luma_acceptance_16x16_u8(ptr noalias noundef readonly %src, i64 noundef %srcW, i64 noundef %srcH, ptr noalias noundef readonly %dst, i64 noundef %dstW, i64 noundef %dstH, ptr noalias noundef writeonly %outMetrics4) #0 {
entry:
  store i64 0, ptr %outMetrics4, align 8
  %o1 = getelementptr i64, ptr %outMetrics4, i64 1
  %o2 = getelementptr i64, ptr %outMetrics4, i64 2
  %o3 = getelementptr i64, ptr %outMetrics4, i64 3
  store i64 0, ptr %o1, align 8
  store i64 0, ptr %o2, align 8
  store i64 1, ptr %o3, align 8
  %sw.ok = icmp ugt i64 %srcW, 0
  %sh.ok = icmp ugt i64 %srcH, 0
  %dw.ok = icmp uge i64 %dstW, 16
  %dh.ok = icmp uge i64 %dstH, 16
  %s.ok = and i1 %sw.ok, %sh.ok
  %d.ok = and i1 %dw.ok, %dh.ok
  %ok = and i1 %s.ok, %d.ok
  br i1 %ok, label %setup, label %exit
setup:
  %sw128 = zext i64 %srcW to i128
  %sh128 = zext i64 %srcH to i128
  %dw128 = zext i64 %dstW to i128
  %dh128 = zext i64 %dstH to i128
  %oneW = icmp eq i64 %srcW, %dstW
  %oneH = icmp eq i64 %srcH, %dstH
  %is1 = and i1 %oneW, %oneH
  %w2 = mul i128 %dw128, 2
  %h2 = mul i128 %dh128, 2
  %twoW = icmp eq i128 %sw128, %w2
  %twoH = icmp eq i128 %sh128, %h2
  %is2 = and i1 %twoW, %twoH
  %w3 = mul i128 %dw128, 3
  %h3 = mul i128 %dh128, 3
  %thrW = icmp eq i128 %sw128, %w3
  %thrH = icmp eq i128 %sh128, %h3
  %is3 = and i1 %thrW, %thrH
  %wide = icmp uge i64 %dstW, 256
  %tall = icmp uge i64 %dstH, 256
  %sx = select i1 %wide, i64 64, i64 16
  %sy = select i1 %tall, i64 64, i64 16
  %xlim = sub i64 %dstW, 16
  %ylim = sub i64 %dstH, 16
  %lastX = sub i64 %srcW, 1
  %lastY = sub i64 %srcH, 1
  %scaleX = shl i128 %sw128, 8
  %scaleY = shl i128 %sh128, 8
  br label %by.loop
by.loop:
  %byi = phi i64 [ 0, %setup ], [ %by.next, %by.latch ]
  %max.y = phi i64 [ 0, %setup ], [ %new.max, %by.latch ]
  %sse.y = phi i64 [ 0, %setup ], [ %new.sse, %by.latch ]
  %pix.y = phi i64 [ 0, %setup ], [ %new.pix, %by.latch ]
  %ok.y = phi i64 [ 1, %setup ], [ %new.ok, %by.latch ]
  br label %bx.loop
bx.loop:
  %bxi = phi i64 [ 0, %by.loop ], [ %bx.next, %block.end ]
  %old.max = phi i64 [ %max.y, %by.loop ], [ %new.max, %block.end ]
  %old.sse = phi i64 [ %sse.y, %by.loop ], [ %new.sse, %block.end ]
  %old.pix = phi i64 [ %pix.y, %by.loop ], [ %new.pix, %block.end ]
  %old.ok = phi i64 [ %ok.y, %by.loop ], [ %new.ok, %block.end ]
  br label %py.loop
py.loop:
  %yy = phi i64 [ 0, %bx.loop ], [ %yy.next, %py.latch ]
  %sad.r = phi i64 [ 0, %bx.loop ], [ %sad.next, %py.latch ]
  %blk.r = phi i64 [ 0, %bx.loop ], [ %blk.next, %py.latch ]
  %ref.r = phi i64 [ 0, %bx.loop ], [ %ref.next, %py.latch ]
  %sse.r = phi i64 [ 0, %bx.loop ], [ %sse.next, %py.latch ]
  %y = add i64 %byi, %yy
  %drow = mul i64 %y, %dstW
  br label %px.loop
px.loop:
  %xx = phi i64 [ 0, %py.loop ], [ %xx.next, %px.latch ]
  %sad = phi i64 [ %sad.r, %py.loop ], [ %sad.next, %px.latch ]
  %blk = phi i64 [ %blk.r, %py.loop ], [ %blk.next, %px.latch ]
  %ref = phi i64 [ %ref.r, %py.loop ], [ %ref.next, %px.latch ]
  %sse = phi i64 [ %sse.r, %py.loop ], [ %sse.next, %px.latch ]
  %x = add i64 %bxi, %xx
  %d.idx = add i64 %drow, %x
  %p.dst = getelementptr i8, ptr %dst, i64 %d.idx
  %b.dst = load i8, ptr %p.dst, align 1
  %v.dst = zext i8 %b.dst to i64
  br i1 %is1, label %mode.1, label %check.2
check.2:
  br i1 %is2, label %mode.2, label %check.3
check.3:
  br i1 %is3, label %mode.3, label %mode.q8
mode.1:
  %s1.row = mul i64 %y, %srcW
  %s1.idx = add i64 %s1.row, %x
  %p.m1 = getelementptr i8, ptr %src, i64 %s1.idx
  %b.m1 = load i8, ptr %p.m1, align 1
  %v.m1 = zext i8 %b.m1 to i64
  br label %px.latch
mode.2:
  %sy2.0 = shl i64 %y, 1
  %sy2.1 = or i64 %sy2.0, 1
  %sx2.0 = shl i64 %x, 1
  %sx2.1 = or i64 %sx2.0, 1
  %sr2.0 = mul i64 %sy2.0, %srcW
  %sr2.1 = mul i64 %sy2.1, %srcW
  %s2.00 = add i64 %sr2.0, %sx2.0
  %s2.01 = add i64 %sr2.0, %sx2.1
  %s2.10 = add i64 %sr2.1, %sx2.0
  %s2.11 = add i64 %sr2.1, %sx2.1
  %p.m2_00 = getelementptr i8, ptr %src, i64 %s2.00
  %b.m2_00 = load i8, ptr %p.m2_00, align 1
  %v.m2_00 = zext i8 %b.m2_00 to i64
  %p.m2_01 = getelementptr i8, ptr %src, i64 %s2.01
  %b.m2_01 = load i8, ptr %p.m2_01, align 1
  %v.m2_01 = zext i8 %b.m2_01 to i64
  %p.m2_10 = getelementptr i8, ptr %src, i64 %s2.10
  %b.m2_10 = load i8, ptr %p.m2_10, align 1
  %v.m2_10 = zext i8 %b.m2_10 to i64
  %p.m2_11 = getelementptr i8, ptr %src, i64 %s2.11
  %b.m2_11 = load i8, ptr %p.m2_11, align 1
  %v.m2_11 = zext i8 %b.m2_11 to i64
  %m2.s0 = add i64 %v.m2_00, %v.m2_01
  %m2.s1 = add i64 %v.m2_10, %v.m2_11
  %m2.sum = add i64 %m2.s0, %m2.s1
  %v.m2 = call i64 @lnir_px_down2x2(i64 %m2.sum)
  br label %px.latch
mode.3:
  %sy3.0 = mul i64 %y, 3
  %sy3.1 = add i64 %sy3.0, 1
  %sy3.2 = add i64 %sy3.0, 2
  %sx3.0 = mul i64 %x, 3
  %sx3.1 = add i64 %sx3.0, 1
  %sx3.2 = add i64 %sx3.0, 2
  %sr3.0 = mul i64 %sy3.0, %srcW
  %sr3.1 = mul i64 %sy3.1, %srcW
  %sr3.2 = mul i64 %sy3.2, %srcW
  %s3.00 = add i64 %sr3.0, %sx3.0
  %s3.01 = add i64 %sr3.0, %sx3.1
  %s3.02 = add i64 %sr3.0, %sx3.2
  %s3.10 = add i64 %sr3.1, %sx3.0
  %s3.11 = add i64 %sr3.1, %sx3.1
  %s3.12 = add i64 %sr3.1, %sx3.2
  %s3.20 = add i64 %sr3.2, %sx3.0
  %s3.21 = add i64 %sr3.2, %sx3.1
  %s3.22 = add i64 %sr3.2, %sx3.2
  %p.m3_00 = getelementptr i8, ptr %src, i64 %s3.00
  %b.m3_00 = load i8, ptr %p.m3_00, align 1
  %v.m3_00 = zext i8 %b.m3_00 to i64
  %p.m3_01 = getelementptr i8, ptr %src, i64 %s3.01
  %b.m3_01 = load i8, ptr %p.m3_01, align 1
  %v.m3_01 = zext i8 %b.m3_01 to i64
  %p.m3_02 = getelementptr i8, ptr %src, i64 %s3.02
  %b.m3_02 = load i8, ptr %p.m3_02, align 1
  %v.m3_02 = zext i8 %b.m3_02 to i64
  %p.m3_10 = getelementptr i8, ptr %src, i64 %s3.10
  %b.m3_10 = load i8, ptr %p.m3_10, align 1
  %v.m3_10 = zext i8 %b.m3_10 to i64
  %p.m3_11 = getelementptr i8, ptr %src, i64 %s3.11
  %b.m3_11 = load i8, ptr %p.m3_11, align 1
  %v.m3_11 = zext i8 %b.m3_11 to i64
  %p.m3_12 = getelementptr i8, ptr %src, i64 %s3.12
  %b.m3_12 = load i8, ptr %p.m3_12, align 1
  %v.m3_12 = zext i8 %b.m3_12 to i64
  %p.m3_20 = getelementptr i8, ptr %src, i64 %s3.20
  %b.m3_20 = load i8, ptr %p.m3_20, align 1
  %v.m3_20 = zext i8 %b.m3_20 to i64
  %p.m3_21 = getelementptr i8, ptr %src, i64 %s3.21
  %b.m3_21 = load i8, ptr %p.m3_21, align 1
  %v.m3_21 = zext i8 %b.m3_21 to i64
  %p.m3_22 = getelementptr i8, ptr %src, i64 %s3.22
  %b.m3_22 = load i8, ptr %p.m3_22, align 1
  %v.m3_22 = zext i8 %b.m3_22 to i64
  %m3.r0a = add i64 %v.m3_00, %v.m3_01
  %m3.r0 = add i64 %m3.r0a, %v.m3_02
  %m3.r1a = add i64 %v.m3_10, %v.m3_11
  %m3.r1 = add i64 %m3.r1a, %v.m3_12
  %m3.r2a = add i64 %v.m3_20, %v.m3_21
  %m3.r2 = add i64 %m3.r2a, %v.m3_22
  %m3.r01 = add i64 %m3.r0, %m3.r1
  %m3.sum = add i64 %m3.r01, %m3.r2
  %v.m3 = call i64 @lnir_px_down3x3_u8(i64 %m3.sum)
  br label %px.latch
mode.q8:
  %y128 = zext i64 %y to i128
  %x128 = zext i64 %x to i128
  %ny = mul i128 %y128, %scaleY
  %nx = mul i128 %x128, %scaleX
  %qy128 = udiv i128 %ny, %dh128
  %qx128 = udiv i128 %nx, %dw128
  %qy = trunc i128 %qy128 to i64
  %qx = trunc i128 %qx128 to i64
  %rawY = lshr i64 %qy, 8
  %rawX = lshr i64 %qx, 8
  %yin = icmp ult i64 %rawY, %srcH
  %xin = icmp ult i64 %rawX, %srcW
  %qsy0 = select i1 %yin, i64 %rawY, i64 %lastY
  %qsx0 = select i1 %xin, i64 %rawX, i64 %lastX
  %qyp1 = add i64 %qsy0, 1
  %qxp1 = add i64 %qsx0, 1
  %qynin = icmp ult i64 %qyp1, %srcH
  %qxnin = icmp ult i64 %qxp1, %srcW
  %qsy1 = select i1 %qynin, i64 %qyp1, i64 %lastY
  %qsx1 = select i1 %qxnin, i64 %qxp1, i64 %lastX
  %fy = and i64 %qy, 255
  %fx = and i64 %qx, 255
  %qr0 = mul i64 %qsy0, %srcW
  %qr1 = mul i64 %qsy1, %srcW
  %sq.00 = add i64 %qr0, %qsx0
  %sq.01 = add i64 %qr0, %qsx1
  %sq.10 = add i64 %qr1, %qsx0
  %sq.11 = add i64 %qr1, %qsx1
  %p.mq_00 = getelementptr i8, ptr %src, i64 %sq.00
  %b.mq_00 = load i8, ptr %p.mq_00, align 1
  %v.mq_00 = zext i8 %b.mq_00 to i64
  %p.mq_01 = getelementptr i8, ptr %src, i64 %sq.01
  %b.mq_01 = load i8, ptr %p.mq_01, align 1
  %v.mq_01 = zext i8 %b.mq_01 to i64
  %p.mq_10 = getelementptr i8, ptr %src, i64 %sq.10
  %b.mq_10 = load i8, ptr %p.mq_10, align 1
  %v.mq_10 = zext i8 %b.mq_10 to i64
  %p.mq_11 = getelementptr i8, ptr %src, i64 %sq.11
  %b.mq_11 = load i8, ptr %p.mq_11, align 1
  %v.mq_11 = zext i8 %b.mq_11 to i64
  %v.mq = call i64 @lnir_px_bilinear_q8(i64 %v.mq_00, i64 %v.mq_01, i64 %v.mq_10, i64 %v.mq_11, i64 %fx, i64 %fy)
  br label %px.latch
px.latch:
  %ref.px = phi i64 [ %v.m1, %mode.1 ], [ %v.m2, %mode.2 ], [ %v.m3, %mode.3 ], [ %v.mq, %mode.q8 ]
  %acc = call i64 @lnir_px_luma_acceptance_accum(i64 %ref.px, i64 %v.dst)
  %d.sad = and i64 %acc, 65535
  %s16 = lshr i64 %acc, 16
  %d.blk = and i64 %s16, 65535
  %s32 = lshr i64 %acc, 32
  %d.ref = and i64 %s32, 65535
  %d.sse = lshr i64 %acc, 48
  %sad.next = add i64 %sad, %d.sad
  %blk.next = add i64 %blk, %d.blk
  %ref.next = add i64 %ref, %d.ref
  %sse.next = add i64 %sse, %d.sse
  %xx.next = add i64 %xx, 1
  %xdone = icmp eq i64 %xx.next, 16
  br i1 %xdone, label %py.latch, label %px.loop
py.latch:
  %yy.next = add i64 %yy, 1
  %ydone = icmp eq i64 %yy.next, 16
  br i1 %ydone, label %block.end, label %py.loop
block.end:
  %gt = icmp ugt i64 %sad.next, %old.max
  %new.max = select i1 %gt, i64 %sad.next, i64 %old.max
  store i64 %new.max, ptr %outMetrics4, align 8
  %new.sse = add i64 %old.sse, %sse.next
  store i64 %new.sse, ptr %o1, align 8
  %new.pix = add i64 %old.pix, 256
  store i64 %new.pix, ptr %o2, align 8
  %new.ok = call i64 @lnir_px_luma_acceptance_gate(i64 %sad.next, i64 %blk.next, i64 %ref.next, i64 %old.ok)
  store i64 %new.ok, ptr %o3, align 8
  %bx.next = add i64 %bxi, %sx
  %more.x = icmp ule i64 %bx.next, %xlim
  br i1 %more.x, label %bx.loop, label %by.latch
by.latch:
  %by.next = add i64 %byi, %sy
  %more.y = icmp ule i64 %by.next, %ylim
  br i1 %more.y, label %by.loop, label %exit
exit:
  ret void
}

define weak_odr dso_local void @lean_native_luma_acceptance_16x16_u16le(ptr noalias noundef readonly %src, i64 noundef %srcW, i64 noundef %srcH, ptr noalias noundef readonly %dst, i64 noundef %dstW, i64 noundef %dstH, ptr noalias noundef writeonly %outMetrics4) #0 {
entry:
  store i64 0, ptr %outMetrics4, align 8
  %o1 = getelementptr i64, ptr %outMetrics4, i64 1
  %o2 = getelementptr i64, ptr %outMetrics4, i64 2
  %o3 = getelementptr i64, ptr %outMetrics4, i64 3
  store i64 0, ptr %o1, align 8
  store i64 0, ptr %o2, align 8
  store i64 1, ptr %o3, align 8
  %sw.ok = icmp ugt i64 %srcW, 0
  %sh.ok = icmp ugt i64 %srcH, 0
  %dw.ok = icmp uge i64 %dstW, 16
  %dh.ok = icmp uge i64 %dstH, 16
  %s.ok = and i1 %sw.ok, %sh.ok
  %d.ok = and i1 %dw.ok, %dh.ok
  %ok = and i1 %s.ok, %d.ok
  br i1 %ok, label %setup, label %exit
setup:
  %sw128 = zext i64 %srcW to i128
  %sh128 = zext i64 %srcH to i128
  %dw128 = zext i64 %dstW to i128
  %dh128 = zext i64 %dstH to i128
  %oneW = icmp eq i64 %srcW, %dstW
  %oneH = icmp eq i64 %srcH, %dstH
  %is1 = and i1 %oneW, %oneH
  %w2 = mul i128 %dw128, 2
  %h2 = mul i128 %dh128, 2
  %twoW = icmp eq i128 %sw128, %w2
  %twoH = icmp eq i128 %sh128, %h2
  %is2 = and i1 %twoW, %twoH
  %w3 = mul i128 %dw128, 3
  %h3 = mul i128 %dh128, 3
  %thrW = icmp eq i128 %sw128, %w3
  %thrH = icmp eq i128 %sh128, %h3
  %is3 = and i1 %thrW, %thrH
  %wide = icmp uge i64 %dstW, 256
  %tall = icmp uge i64 %dstH, 256
  %sx = select i1 %wide, i64 64, i64 16
  %sy = select i1 %tall, i64 64, i64 16
  %xlim = sub i64 %dstW, 16
  %ylim = sub i64 %dstH, 16
  %lastX = sub i64 %srcW, 1
  %lastY = sub i64 %srcH, 1
  %scaleX = shl i128 %sw128, 8
  %scaleY = shl i128 %sh128, 8
  br label %by.loop
by.loop:
  %byi = phi i64 [ 0, %setup ], [ %by.next, %by.latch ]
  %max.y = phi i64 [ 0, %setup ], [ %new.max, %by.latch ]
  %sse.y = phi i64 [ 0, %setup ], [ %new.sse, %by.latch ]
  %pix.y = phi i64 [ 0, %setup ], [ %new.pix, %by.latch ]
  %ok.y = phi i64 [ 1, %setup ], [ %new.ok, %by.latch ]
  br label %bx.loop
bx.loop:
  %bxi = phi i64 [ 0, %by.loop ], [ %bx.next, %block.end ]
  %old.max = phi i64 [ %max.y, %by.loop ], [ %new.max, %block.end ]
  %old.sse = phi i64 [ %sse.y, %by.loop ], [ %new.sse, %block.end ]
  %old.pix = phi i64 [ %pix.y, %by.loop ], [ %new.pix, %block.end ]
  %old.ok = phi i64 [ %ok.y, %by.loop ], [ %new.ok, %block.end ]
  br label %py.loop
py.loop:
  %yy = phi i64 [ 0, %bx.loop ], [ %yy.next, %py.latch ]
  %sad.r = phi i64 [ 0, %bx.loop ], [ %sad.next, %py.latch ]
  %blk.r = phi i64 [ 0, %bx.loop ], [ %blk.next, %py.latch ]
  %ref.r = phi i64 [ 0, %bx.loop ], [ %ref.next, %py.latch ]
  %sse.r = phi i64 [ 0, %bx.loop ], [ %sse.next, %py.latch ]
  %y = add i64 %byi, %yy
  %drow = mul i64 %y, %dstW
  br label %px.loop
px.loop:
  %xx = phi i64 [ 0, %py.loop ], [ %xx.next, %px.latch ]
  %sad = phi i64 [ %sad.r, %py.loop ], [ %sad.next, %px.latch ]
  %blk = phi i64 [ %blk.r, %py.loop ], [ %blk.next, %px.latch ]
  %ref = phi i64 [ %ref.r, %py.loop ], [ %ref.next, %px.latch ]
  %sse = phi i64 [ %sse.r, %py.loop ], [ %sse.next, %px.latch ]
  %x = add i64 %bxi, %xx
  %d.idx = add i64 %drow, %x
  %p.dst = getelementptr i16, ptr %dst, i64 %d.idx
  %u.dst = load i16, ptr %p.dst, align 1
  %r.dst = zext i16 %u.dst to i64
  %v.dst = call i64 @lnir_px_extract_u16le_msb8(i64 %r.dst)
  br i1 %is1, label %mode.1, label %check.2
check.2:
  br i1 %is2, label %mode.2, label %check.3
check.3:
  br i1 %is3, label %mode.3, label %mode.q8
mode.1:
  %s1.row = mul i64 %y, %srcW
  %s1.idx = add i64 %s1.row, %x
  %p.m1 = getelementptr i16, ptr %src, i64 %s1.idx
  %u.m1 = load i16, ptr %p.m1, align 1
  %r.m1 = zext i16 %u.m1 to i64
  %v.m1 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m1)
  br label %px.latch
mode.2:
  %sy2.0 = shl i64 %y, 1
  %sy2.1 = or i64 %sy2.0, 1
  %sx2.0 = shl i64 %x, 1
  %sx2.1 = or i64 %sx2.0, 1
  %sr2.0 = mul i64 %sy2.0, %srcW
  %sr2.1 = mul i64 %sy2.1, %srcW
  %s2.00 = add i64 %sr2.0, %sx2.0
  %s2.01 = add i64 %sr2.0, %sx2.1
  %s2.10 = add i64 %sr2.1, %sx2.0
  %s2.11 = add i64 %sr2.1, %sx2.1
  %p.m2_00 = getelementptr i16, ptr %src, i64 %s2.00
  %u.m2_00 = load i16, ptr %p.m2_00, align 1
  %r.m2_00 = zext i16 %u.m2_00 to i64
  %v.m2_00 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m2_00)
  %p.m2_01 = getelementptr i16, ptr %src, i64 %s2.01
  %u.m2_01 = load i16, ptr %p.m2_01, align 1
  %r.m2_01 = zext i16 %u.m2_01 to i64
  %v.m2_01 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m2_01)
  %p.m2_10 = getelementptr i16, ptr %src, i64 %s2.10
  %u.m2_10 = load i16, ptr %p.m2_10, align 1
  %r.m2_10 = zext i16 %u.m2_10 to i64
  %v.m2_10 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m2_10)
  %p.m2_11 = getelementptr i16, ptr %src, i64 %s2.11
  %u.m2_11 = load i16, ptr %p.m2_11, align 1
  %r.m2_11 = zext i16 %u.m2_11 to i64
  %v.m2_11 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m2_11)
  %m2.s0 = add i64 %v.m2_00, %v.m2_01
  %m2.s1 = add i64 %v.m2_10, %v.m2_11
  %m2.sum = add i64 %m2.s0, %m2.s1
  %v.m2 = call i64 @lnir_px_down2x2(i64 %m2.sum)
  br label %px.latch
mode.3:
  %sy3.0 = mul i64 %y, 3
  %sy3.1 = add i64 %sy3.0, 1
  %sy3.2 = add i64 %sy3.0, 2
  %sx3.0 = mul i64 %x, 3
  %sx3.1 = add i64 %sx3.0, 1
  %sx3.2 = add i64 %sx3.0, 2
  %sr3.0 = mul i64 %sy3.0, %srcW
  %sr3.1 = mul i64 %sy3.1, %srcW
  %sr3.2 = mul i64 %sy3.2, %srcW
  %s3.00 = add i64 %sr3.0, %sx3.0
  %s3.01 = add i64 %sr3.0, %sx3.1
  %s3.02 = add i64 %sr3.0, %sx3.2
  %s3.10 = add i64 %sr3.1, %sx3.0
  %s3.11 = add i64 %sr3.1, %sx3.1
  %s3.12 = add i64 %sr3.1, %sx3.2
  %s3.20 = add i64 %sr3.2, %sx3.0
  %s3.21 = add i64 %sr3.2, %sx3.1
  %s3.22 = add i64 %sr3.2, %sx3.2
  %p.m3_00 = getelementptr i16, ptr %src, i64 %s3.00
  %u.m3_00 = load i16, ptr %p.m3_00, align 1
  %r.m3_00 = zext i16 %u.m3_00 to i64
  %v.m3_00 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_00)
  %p.m3_01 = getelementptr i16, ptr %src, i64 %s3.01
  %u.m3_01 = load i16, ptr %p.m3_01, align 1
  %r.m3_01 = zext i16 %u.m3_01 to i64
  %v.m3_01 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_01)
  %p.m3_02 = getelementptr i16, ptr %src, i64 %s3.02
  %u.m3_02 = load i16, ptr %p.m3_02, align 1
  %r.m3_02 = zext i16 %u.m3_02 to i64
  %v.m3_02 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_02)
  %p.m3_10 = getelementptr i16, ptr %src, i64 %s3.10
  %u.m3_10 = load i16, ptr %p.m3_10, align 1
  %r.m3_10 = zext i16 %u.m3_10 to i64
  %v.m3_10 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_10)
  %p.m3_11 = getelementptr i16, ptr %src, i64 %s3.11
  %u.m3_11 = load i16, ptr %p.m3_11, align 1
  %r.m3_11 = zext i16 %u.m3_11 to i64
  %v.m3_11 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_11)
  %p.m3_12 = getelementptr i16, ptr %src, i64 %s3.12
  %u.m3_12 = load i16, ptr %p.m3_12, align 1
  %r.m3_12 = zext i16 %u.m3_12 to i64
  %v.m3_12 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_12)
  %p.m3_20 = getelementptr i16, ptr %src, i64 %s3.20
  %u.m3_20 = load i16, ptr %p.m3_20, align 1
  %r.m3_20 = zext i16 %u.m3_20 to i64
  %v.m3_20 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_20)
  %p.m3_21 = getelementptr i16, ptr %src, i64 %s3.21
  %u.m3_21 = load i16, ptr %p.m3_21, align 1
  %r.m3_21 = zext i16 %u.m3_21 to i64
  %v.m3_21 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_21)
  %p.m3_22 = getelementptr i16, ptr %src, i64 %s3.22
  %u.m3_22 = load i16, ptr %p.m3_22, align 1
  %r.m3_22 = zext i16 %u.m3_22 to i64
  %v.m3_22 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.m3_22)
  %m3.r0a = add i64 %v.m3_00, %v.m3_01
  %m3.r0 = add i64 %m3.r0a, %v.m3_02
  %m3.r1a = add i64 %v.m3_10, %v.m3_11
  %m3.r1 = add i64 %m3.r1a, %v.m3_12
  %m3.r2a = add i64 %v.m3_20, %v.m3_21
  %m3.r2 = add i64 %m3.r2a, %v.m3_22
  %m3.r01 = add i64 %m3.r0, %m3.r1
  %m3.sum = add i64 %m3.r01, %m3.r2
  %v.m3 = call i64 @lnir_px_down3x3_u8(i64 %m3.sum)
  br label %px.latch
mode.q8:
  %y128 = zext i64 %y to i128
  %x128 = zext i64 %x to i128
  %ny = mul i128 %y128, %scaleY
  %nx = mul i128 %x128, %scaleX
  %qy128 = udiv i128 %ny, %dh128
  %qx128 = udiv i128 %nx, %dw128
  %qy = trunc i128 %qy128 to i64
  %qx = trunc i128 %qx128 to i64
  %rawY = lshr i64 %qy, 8
  %rawX = lshr i64 %qx, 8
  %yin = icmp ult i64 %rawY, %srcH
  %xin = icmp ult i64 %rawX, %srcW
  %qsy0 = select i1 %yin, i64 %rawY, i64 %lastY
  %qsx0 = select i1 %xin, i64 %rawX, i64 %lastX
  %qyp1 = add i64 %qsy0, 1
  %qxp1 = add i64 %qsx0, 1
  %qynin = icmp ult i64 %qyp1, %srcH
  %qxnin = icmp ult i64 %qxp1, %srcW
  %qsy1 = select i1 %qynin, i64 %qyp1, i64 %lastY
  %qsx1 = select i1 %qxnin, i64 %qxp1, i64 %lastX
  %fy = and i64 %qy, 255
  %fx = and i64 %qx, 255
  %qr0 = mul i64 %qsy0, %srcW
  %qr1 = mul i64 %qsy1, %srcW
  %sq.00 = add i64 %qr0, %qsx0
  %sq.01 = add i64 %qr0, %qsx1
  %sq.10 = add i64 %qr1, %qsx0
  %sq.11 = add i64 %qr1, %qsx1
  %p.mq_00 = getelementptr i16, ptr %src, i64 %sq.00
  %u.mq_00 = load i16, ptr %p.mq_00, align 1
  %r.mq_00 = zext i16 %u.mq_00 to i64
  %v.mq_00 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.mq_00)
  %p.mq_01 = getelementptr i16, ptr %src, i64 %sq.01
  %u.mq_01 = load i16, ptr %p.mq_01, align 1
  %r.mq_01 = zext i16 %u.mq_01 to i64
  %v.mq_01 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.mq_01)
  %p.mq_10 = getelementptr i16, ptr %src, i64 %sq.10
  %u.mq_10 = load i16, ptr %p.mq_10, align 1
  %r.mq_10 = zext i16 %u.mq_10 to i64
  %v.mq_10 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.mq_10)
  %p.mq_11 = getelementptr i16, ptr %src, i64 %sq.11
  %u.mq_11 = load i16, ptr %p.mq_11, align 1
  %r.mq_11 = zext i16 %u.mq_11 to i64
  %v.mq_11 = call i64 @lnir_px_extract_u16le_msb8(i64 %r.mq_11)
  %v.mq = call i64 @lnir_px_bilinear_q8(i64 %v.mq_00, i64 %v.mq_01, i64 %v.mq_10, i64 %v.mq_11, i64 %fx, i64 %fy)
  br label %px.latch
px.latch:
  %ref.px = phi i64 [ %v.m1, %mode.1 ], [ %v.m2, %mode.2 ], [ %v.m3, %mode.3 ], [ %v.mq, %mode.q8 ]
  %acc = call i64 @lnir_px_luma_acceptance_accum(i64 %ref.px, i64 %v.dst)
  %d.sad = and i64 %acc, 65535
  %s16 = lshr i64 %acc, 16
  %d.blk = and i64 %s16, 65535
  %s32 = lshr i64 %acc, 32
  %d.ref = and i64 %s32, 65535
  %d.sse = lshr i64 %acc, 48
  %sad.next = add i64 %sad, %d.sad
  %blk.next = add i64 %blk, %d.blk
  %ref.next = add i64 %ref, %d.ref
  %sse.next = add i64 %sse, %d.sse
  %xx.next = add i64 %xx, 1
  %xdone = icmp eq i64 %xx.next, 16
  br i1 %xdone, label %py.latch, label %px.loop
py.latch:
  %yy.next = add i64 %yy, 1
  %ydone = icmp eq i64 %yy.next, 16
  br i1 %ydone, label %block.end, label %py.loop
block.end:
  %gt = icmp ugt i64 %sad.next, %old.max
  %new.max = select i1 %gt, i64 %sad.next, i64 %old.max
  store i64 %new.max, ptr %outMetrics4, align 8
  %new.sse = add i64 %old.sse, %sse.next
  store i64 %new.sse, ptr %o1, align 8
  %new.pix = add i64 %old.pix, 256
  store i64 %new.pix, ptr %o2, align 8
  %new.ok = call i64 @lnir_px_luma_acceptance_gate(i64 %sad.next, i64 %blk.next, i64 %ref.next, i64 %old.ok)
  store i64 %new.ok, ptr %o3, align 8
  %bx.next = add i64 %bxi, %sx
  %more.x = icmp ule i64 %bx.next, %xlim
  br i1 %more.x, label %bx.loop, label %by.latch
by.latch:
  %by.next = add i64 %byi, %sy
  %more.y = icmp ule i64 %by.next, %ylim
  br i1 %more.y, label %by.loop, label %exit
exit:
  ret void
}

; LNIRDecl: swscale_luma_gain_bias_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @swscale_luma_gain_bias_simd(ptr noalias noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v111 = alloca ptr, align 8
  store ptr null, ptr %slot_v111, align 8
  %slot_v112 = alloca ptr, align 8
  store ptr null, ptr %slot_v112, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca ptr, align 8
  store ptr null, ptr %slot_v6, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  %slot_v9 = alloca i64, align 8
  store i64 0, ptr %slot_v9, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  store i64 0, ptr %slot_v3, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v4, align 8
  %ldp_3 = load ptr, ptr %slot_v0, align 8
  %cow_rc_4 = load i32, ptr %ldp_3, align 4
  %cow_excl_5 = icmp eq i32 %cow_rc_4, 1
  %cow_exp_6 = call i1 @llvm.expect.i1(i1 %cow_excl_5, i1 true)
  br i1 %cow_exp_6, label %cow_fast_7, label %cow_slow_8
cow_fast_7:
  store ptr %ldp_3, ptr %slot_v111, align 8
  br label %cow_merge_9
cow_slow_8:
  %cow_cloned_10 = call ptr @lean_native_ensure_exclusive(ptr %ldp_3)
  store ptr %cow_cloned_10, ptr %slot_v111, align 8
  br label %cow_merge_9
cow_merge_9:
  %ldp_11 = load ptr, ptr %slot_v111, align 8
  %data_ptr_12 = getelementptr inbounds i64, ptr %ldp_11, i64 3
  store ptr %data_ptr_12, ptr %slot_v112, align 8
  %ld_13 = load i64, ptr %slot_v3, align 8
  %ld_14 = load i64, ptr %slot_v4, align 8
  store i64 %ld_13, ptr %slot_v5, align 8
  %ldp_15 = load ptr, ptr %slot_v111, align 8
  store ptr %ldp_15, ptr %slot_v6, align 8
  br label %loop_hdr_16
loop_hdr_16:
  %ld_20 = load i64, ptr %slot_v5, align 8
  %loop_cmp_21 = icmp ult i64 %ld_20, %ld_14
  br i1 %loop_cmp_21, label %loop_body_17, label %loop_exit_19
loop_body_17:
  %ldp_22 = load ptr, ptr %slot_v112, align 8
  %ld_23 = load i64, ptr %slot_v5, align 8
  %rld_gep_24 = getelementptr inbounds i64, ptr %ldp_22, i64 %ld_23
  %rld_val_25 = load i64, ptr %rld_gep_24, align 8
  store i64 %rld_val_25, ptr %slot_v8, align 8
  %ld_26 = load i64, ptr %slot_v8, align 8
  %ld_27 = load i64, ptr %slot_v1, align 8
  %ld_28 = load i64, ptr %slot_v2, align 8
  %fma_mul_29 = mul i64 %ld_26, %ld_27
  %fma_add_30 = add i64 %fma_mul_29, %ld_28
  store i64 %fma_add_30, ptr %slot_v9, align 8
  %ldp_31 = load ptr, ptr %slot_v112, align 8
  %ld_32 = load i64, ptr %slot_v5, align 8
  %ld_33 = load i64, ptr %slot_v9, align 8
  %rst_gep_34 = getelementptr inbounds i64, ptr %ldp_31, i64 %ld_32
  store i64 %ld_33, ptr %rst_gep_34, align 8
  %ldp_35 = load ptr, ptr %slot_v6, align 8
  store ptr %ldp_35, ptr %slot_v6, align 8
  br label %loop_latch_18
loop_latch_18:
  %ld_36 = load i64, ptr %slot_v5, align 8
  %loop_next_37 = add nuw nsw i64 %ld_36, 1
  store i64 %loop_next_37, ptr %slot_v5, align 8
  br label %loop_hdr_16, !llvm.loop !0
loop_exit_19:
  %ldp_38 = load ptr, ptr %slot_v6, align 8
  ret ptr %ldp_38
}

; LNIRDecl: flac_lpc_autocorr_dot_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @flac_lpc_autocorr_dot_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %p_in1_18 = getelementptr inbounds i64, ptr %par_in1_data_9, i64 %par_iv_14
  %v_in1_19 = load i64, ptr %p_in1_18, align 8
  %zm_mul_20 = mul i64 %v_in0_17, %v_in1_19
  %p_out_21 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %zm_mul_20, ptr %p_out_21, align 8
  %par_iv_next_22 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_22, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_23 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_23
}

; LNIRDecl: opus_celt_pvq_mix_saxpy_gpu (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @opus_celt_pvq_mix_saxpy_gpu(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %p_in1_18 = getelementptr inbounds i64, ptr %par_in1_data_9, i64 %par_iv_14
  %v_in1_19 = load i64, ptr %p_in1_18, align 8
  %sax_mul_20 = mul i64 %v_in0_17, 4
  %sax_add_21 = add i64 %sax_mul_20, %v_in1_19
  %p_out_22 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sax_add_21, ptr %p_out_22, align 8
  %par_iv_next_23 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_23, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_24 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_24
}

; LNIRDecl: av1_wiener_3tap_sym_gpu (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @av1_wiener_3tap_sym_gpu(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %alu_30 = mul i64 %cs_value_25, 10
  %fma_mul_31 = mul i64 %cs_value_21, 3
  %fma_add_32 = add i64 %fma_mul_31, %alu_30
  %fma_mul_33 = mul i64 %cs_value_29, 3
  %fma_add_34 = add i64 %fma_mul_33, %fma_add_32
  %p_out_35 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %fma_add_34, ptr %p_out_35, align 8
  %par_iv_next_36 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_36, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_37 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_37
}

; LNIRDecl: av1_cdef_fma_blend_gpu (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @av1_cdef_fma_blend_gpu(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %fma_mul_30 = mul i64 %cs_value_21, %cs_value_25
  %fma_add_31 = add i64 %fma_mul_30, %cs_value_29
  %p_out_32 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %fma_add_31, ptr %p_out_32, align 8
  %par_iv_next_33 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_33, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_34 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_34
}

; LNIRDecl: h264_idct_tuple_accum_sroa (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @h264_idct_tuple_accum_sroa(i64 noundef %arg_v0, i64 noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  %slot_v9 = alloca i64, align 8
  store i64 0, ptr %slot_v9, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 0, ptr %slot_v2, align 8
  %ld_0 = load i64, ptr %slot_v2, align 8
  %ld_1 = load i64, ptr %slot_v0, align 8
  store i64 %ld_0, ptr %slot_v3, align 8
  %ld_2 = load i64, ptr %slot_v1, align 8
  store i64 %ld_2, ptr %slot_v4, align 8
  br label %loop_hdr_3
loop_hdr_3:
  %ld_7 = load i64, ptr %slot_v3, align 8
  %loop_cmp_8 = icmp ult i64 %ld_7, %ld_1
  br i1 %loop_cmp_8, label %loop_body_4, label %loop_exit_6
loop_body_4:
  %ld_9 = load i64, ptr %slot_v4, align 8
  %ld_10 = load i64, ptr %slot_v3, align 8
  %alu_11 = add i64 %ld_9, %ld_10
  store i64 %alu_11, ptr %slot_v5, align 8
  %ld_12 = load i64, ptr %slot_v3, align 8
  %alu_13 = shl i64 %ld_12, 1
  store i64 %alu_13, ptr %slot_v6, align 8
  %ld_14 = load i64, ptr %slot_v5, align 8
  store i64 %ld_14, ptr %slot_v8, align 8
  %ld_15 = load i64, ptr %slot_v6, align 8
  store i64 %ld_15, ptr %slot_v9, align 8
  %ld_16 = load i64, ptr %slot_v8, align 8
  %ld_17 = load i64, ptr %slot_v9, align 8
  %alu_18 = add i64 %ld_16, %ld_17
  store i64 %alu_18, ptr %slot_v10, align 8
  %ld_19 = load i64, ptr %slot_v10, align 8
  store i64 %ld_19, ptr %slot_v4, align 8
  br label %loop_latch_5
loop_latch_5:
  %ld_20 = load i64, ptr %slot_v3, align 8
  %loop_next_21 = add nuw nsw i64 %ld_20, 1
  store i64 %loop_next_21, ptr %slot_v3, align 8
  br label %loop_hdr_3, !llvm.loop !6
loop_exit_6:
  %ld_22 = load i64, ptr %slot_v4, align 8
  ret i64 %ld_22
}

; LNIRDecl: bframe_bipred_blend_gpu (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @bframe_bipred_blend_gpu(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %p_in1_18 = getelementptr inbounds i64, ptr %par_in1_data_9, i64 %par_iv_14
  %v_in1_19 = load i64, ptr %p_in1_18, align 8
  %sax_mul_20 = mul i64 %v_in0_17, 1
  %sax_add_21 = add i64 %sax_mul_20, %v_in1_19
  %p_out_22 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sax_add_21, ptr %p_out_22, align 8
  %par_iv_next_23 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_23, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_24 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_24
}

; LNIRDecl: hevc_sao_band_offset_add_gpu (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @hevc_sao_band_offset_add_gpu(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %p_in1_18 = getelementptr inbounds i64, ptr %par_in1_data_9, i64 %par_iv_14
  %v_in1_19 = load i64, ptr %p_in1_18, align 8
  %za_add_20 = add i64 %v_in0_17, %v_in1_19
  %p_out_21 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %za_add_20, ptr %p_out_21, align 8
  %par_iv_next_22 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_22, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_23 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_23
}

; LNIRDecl: aac_imdct_window_mul_gpu (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @aac_imdct_window_mul_gpu(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %p_in1_18 = getelementptr inbounds i64, ptr %par_in1_data_9, i64 %par_iv_14
  %v_in1_19 = load i64, ptr %p_in1_18, align 8
  %zm_mul_20 = mul i64 %v_in0_17, %v_in1_19
  %p_out_21 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %zm_mul_20, ptr %p_out_21, align 8
  %par_iv_next_22 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_22, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_23 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_23
}

; LNIRDecl: prores_qscale_map_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @prores_qscale_map_simd(ptr noalias noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v0, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v2, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %msa_mul_18 = mul i64 %v_in0_17, 16
  %msa_add_19 = add i64 %msa_mul_18, 8
  %p_out_20 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %msa_add_19, ptr %p_out_20, align 8
  %par_iv_next_21 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_21, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_22 = load ptr, ptr %slot_v2, align 8
  ret ptr %ldp_22
}

; LNIRDecl: boxblur_div9_recip_shift_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @boxblur_div9_recip_shift_simd(ptr noalias noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v0, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v2, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %alu_22 = add i64 %cs_value_21, 4
  %alu_23 = mul i64 %alu_22, 7282
  %alu_24 = lshr i64 %alu_23, 16
  %p_out_25 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_24, ptr %p_out_25, align 8
  %par_iv_next_26 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_26, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_27 = load ptr, ptr %slot_v2, align 8
  ret ptr %ldp_27
}

; LNIRDecl: pq10_studio_clamp_select_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @pq10_studio_clamp_select_simd(ptr noalias noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v0, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v2, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %cmp_lt_23 = icmp ult i64 %cs_value_21, 64
  %alu_22 = zext i1 %cmp_lt_23 to i64
  %cmp_lt_25 = icmp ult i64 940, %cs_value_21
  %alu_24 = zext i1 %cmp_lt_25 to i64
  %sel_cond_26 = icmp ne i64 %alu_24, 0
  %sel_27 = select i1 %sel_cond_26, i64 940, i64 %cs_value_21
  %sel_cond_28 = icmp ne i64 %alu_22, 0
  %sel_29 = select i1 %sel_cond_28, i64 64, i64 %sel_27
  %p_out_30 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sel_29, ptr %p_out_30, align 8
  %par_iv_next_31 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_31, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_32 = load ptr, ptr %slot_v2, align 8
  ret ptr %ldp_32
}

; LNIRDecl: swscale_down2x2_box_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @swscale_down2x2_box_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %alu_26 = add i64 %cs_value_21, %cs_value_25
  %alu_27 = add i64 %alu_26, 2
  %alu_28 = lshr i64 %alu_27, 2
  %p_out_29 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_28, ptr %p_out_29, align 8
  %par_iv_next_30 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_30, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_31 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_31
}

; LNIRDecl: swscale_down3x3_box_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @swscale_down3x3_box_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %alu_30 = add i64 %cs_value_21, %cs_value_25
  %alu_31 = add i64 %alu_30, %cs_value_29
  %alu_32 = add i64 %alu_31, 4
  %alu_33 = mul i64 %alu_32, 7282
  %alu_34 = lshr i64 %alu_33, 16
  %p_out_35 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_34, ptr %p_out_35, align 8
  %par_iv_next_36 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_36, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_37 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_37
}

; LNIRDecl: swscale_down3to2_bilinear_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @swscale_down3to2_bilinear_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %alu_26 = shl i64 %cs_value_21, 1
  %alu_27 = add i64 %alu_26, %cs_value_25
  %alu_28 = add i64 %alu_27, 4
  %alu_29 = mul i64 %alu_28, 7282
  %alu_30 = lshr i64 %alu_29, 16
  %p_out_31 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_30, ptr %p_out_31, align 8
  %par_iv_next_32 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_32, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_33 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_33
}

; LNIRDecl: av1_cdef_dir_filter_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @av1_cdef_dir_filter_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %alu_30 = add i64 %cs_value_25, %cs_value_29
  %alu_31 = add i64 %alu_30, 2
  %alu_32 = lshr i64 %alu_31, 2
  %alu_33 = add i64 %cs_value_21, %alu_32
  %p_out_34 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_33, ptr %p_out_34, align 8
  %par_iv_next_35 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_35, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_36 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_36
}

; LNIRDecl: extract_u16le_msb8_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @extract_u16le_msb8_simd(ptr noalias noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v0, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v2, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %alu_22 = lshr i64 %cs_value_21, 2
  %alu_23 = and i64 %alu_22, 255
  %p_out_24 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_23, ptr %p_out_24, align 8
  %par_iv_next_25 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_25, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  ret ptr %ldp_26
}

; LNIRDecl: luma_stats_moments_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @luma_stats_moments_simd(ptr noalias noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v0, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v2, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %alu_22 = mul i64 %cs_value_21, %cs_value_21
  %alu_23 = shl i64 %alu_22, 32
  %alu_24 = and i64 %cs_value_21, 4294967295
  %alu_25 = or i64 %alu_23, %alu_24
  %p_out_26 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_25, ptr %p_out_26, align 8
  %par_iv_next_27 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_27, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_28 = load ptr, ptr %slot_v2, align 8
  ret ptr %ldp_28
}

; LNIRDecl: luma_stats_pack_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @luma_stats_pack_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %cmp_lt_27 = icmp ult i64 0, %cs_value_25
  %alu_26 = zext i1 %cmp_lt_27 to i64
  %alu_28 = and i64 %cs_value_21, 4294967295
  %div_z_31 = icmp eq i64 %cs_value_25, 0
  %div_rhs_30 = select i1 %div_z_31, i64 1, i64 %cs_value_25
  %alu_29 = udiv i64 %alu_28, %div_rhs_30
  %alu_32 = and i64 %cs_value_21, 4294967295
  %div_z_35 = icmp eq i64 %cs_value_25, 0
  %div_rhs_34 = select i1 %div_z_35, i64 1, i64 %cs_value_25
  %alu_33 = udiv i64 %alu_32, %div_rhs_34
  %alu_36 = mul i64 %alu_29, %alu_33
  %alu_37 = lshr i64 %cs_value_21, 32
  %div_z_40 = icmp eq i64 %cs_value_25, 0
  %div_rhs_39 = select i1 %div_z_40, i64 1, i64 %cs_value_25
  %alu_38 = udiv i64 %alu_37, %div_rhs_39
  %cmp_lt_42 = icmp ult i64 %alu_36, %alu_38
  %alu_41 = zext i1 %cmp_lt_42 to i64
  %alu_43 = lshr i64 %cs_value_21, 32
  %div_z_46 = icmp eq i64 %cs_value_25, 0
  %div_rhs_45 = select i1 %div_z_46, i64 1, i64 %cs_value_25
  %alu_44 = udiv i64 %alu_43, %div_rhs_45
  %alu_47 = and i64 %cs_value_21, 4294967295
  %div_z_50 = icmp eq i64 %cs_value_25, 0
  %div_rhs_49 = select i1 %div_z_50, i64 1, i64 %cs_value_25
  %alu_48 = udiv i64 %alu_47, %div_rhs_49
  %alu_51 = and i64 %cs_value_21, 4294967295
  %div_z_54 = icmp eq i64 %cs_value_25, 0
  %div_rhs_53 = select i1 %div_z_54, i64 1, i64 %cs_value_25
  %alu_52 = udiv i64 %alu_51, %div_rhs_53
  %alu_55 = mul i64 %alu_48, %alu_52
  %alu_56 = sub i64 %alu_44, %alu_55
  %sel_cond_57 = icmp ne i64 %alu_41, 0
  %sel_58 = select i1 %sel_cond_57, i64 %alu_56, i64 0
  %alu_59 = shl i64 %sel_58, 32
  %alu_60 = and i64 %cs_value_21, 4294967295
  %div_z_63 = icmp eq i64 %cs_value_25, 0
  %div_rhs_62 = select i1 %div_z_63, i64 1, i64 %cs_value_25
  %alu_61 = udiv i64 %alu_60, %div_rhs_62
  %alu_64 = and i64 %alu_61, 4294967295
  %alu_65 = or i64 %alu_59, %alu_64
  %sel_cond_66 = icmp ne i64 %alu_26, 0
  %sel_67 = select i1 %sel_cond_66, i64 %alu_65, i64 0
  %p_out_68 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sel_67, ptr %p_out_68, align 8
  %par_iv_next_69 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_69, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_70 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_70
}

; LNIRDecl: luma_acceptance_accum_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @luma_acceptance_accum_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %cmp_le_27 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_26 = zext i1 %cmp_le_27 to i64
  %alu_28 = sub i64 %cs_value_21, %cs_value_25
  %alu_29 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_30 = icmp ne i64 %alu_26, 0
  %sel_31 = select i1 %sel_cond_30, i64 %alu_28, i64 %alu_29
  %cmp_le_33 = icmp ule i64 16, %cs_value_21
  %alu_32 = zext i1 %cmp_le_33 to i64
  %alu_34 = sub i64 %cs_value_21, 16
  %alu_35 = sub i64 16, %cs_value_21
  %sel_cond_36 = icmp ne i64 %alu_32, 0
  %sel_37 = select i1 %sel_cond_36, i64 %alu_34, i64 %alu_35
  %alu_38 = shl i64 %sel_37, 16
  %alu_39 = or i64 %sel_31, %alu_38
  %alu_40 = shl i64 %cs_value_21, 32
  %alu_41 = or i64 %alu_39, %alu_40
  %cmp_le_43 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_42 = zext i1 %cmp_le_43 to i64
  %alu_44 = sub i64 %cs_value_21, %cs_value_25
  %alu_45 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_46 = icmp ne i64 %alu_42, 0
  %sel_47 = select i1 %sel_cond_46, i64 %alu_44, i64 %alu_45
  %cmp_le_49 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_48 = zext i1 %cmp_le_49 to i64
  %alu_50 = sub i64 %cs_value_21, %cs_value_25
  %alu_51 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_52 = icmp ne i64 %alu_48, 0
  %sel_53 = select i1 %sel_cond_52, i64 %alu_50, i64 %alu_51
  %alu_54 = mul i64 %sel_47, %sel_53
  %alu_55 = shl i64 %alu_54, 48
  %alu_56 = or i64 %alu_41, %alu_55
  %p_out_57 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_56, ptr %p_out_57, align 8
  %par_iv_next_58 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_58, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_59 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_59
}

; LNIRDecl: luma_acceptance_gate_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @luma_acceptance_gate_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %cmp_le_31 = icmp ule i64 6144, %cs_value_29
  %alu_30 = zext i1 %cmp_le_31 to i64
  %cmp_le_33 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_32 = zext i1 %cmp_le_33 to i64
  %sel_cond_34 = icmp ne i64 %alu_32, 0
  %sel_35 = select i1 %sel_cond_34, i64 0, i64 1
  %sel_cond_36 = icmp ne i64 %alu_30, 0
  %sel_37 = select i1 %sel_cond_36, i64 %sel_35, i64 1
  %p_out_38 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sel_37, ptr %p_out_38, align 8
  %par_iv_next_39 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_39, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_40 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_40
}

; LNIRDecl: bilinear_q8_blend_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @bilinear_q8_blend_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %alu_30 = sub i64 256, %cs_value_29
  %alu_31 = mul i64 %cs_value_25, %cs_value_29
  %fma_mul_32 = mul i64 %cs_value_21, %alu_30
  %fma_add_33 = add i64 %fma_mul_32, %alu_31
  %p_out_34 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %fma_add_33, ptr %p_out_34, align 8
  %par_iv_next_35 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_35, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_36 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_36
}

; LNIRDecl: bilinear_q8_pack_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @bilinear_q8_pack_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %alu_30 = sub i64 256, %cs_value_29
  %alu_31 = mul i64 %cs_value_25, %cs_value_29
  %fma_mul_32 = mul i64 %cs_value_21, %alu_30
  %fma_add_33 = add i64 %fma_mul_32, %alu_31
  %alu_34 = add i64 %fma_add_33, 32768
  %alu_35 = lshr i64 %alu_34, 16
  %p_out_36 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_35, ptr %p_out_36, align 8
  %par_iv_next_37 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_37, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_38 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_38
}

; LNIRDecl: bilinear_q8_clamp10_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @bilinear_q8_clamp10_simd(ptr noalias noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v0, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v2, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %cmp_lt_23 = icmp ult i64 1023, %cs_value_21
  %alu_22 = zext i1 %cmp_lt_23 to i64
  %sel_cond_24 = icmp ne i64 %alu_22, 0
  %sel_25 = select i1 %sel_cond_24, i64 1023, i64 %cs_value_21
  %p_out_26 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sel_25, ptr %p_out_26, align 8
  %par_iv_next_27 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_27, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_28 = load ptr, ptr %slot_v2, align 8
  ret ptr %ldp_28
}

; LNIRDecl: av1_cdef_tap_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @av1_cdef_tap_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %cmp_le_31 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_30 = zext i1 %cmp_le_31 to i64
  %alu_32 = and i64 %cs_value_29, 2147483647
  %cmp_le_34 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_33 = zext i1 %cmp_le_34 to i64
  %alu_35 = sub i64 %cs_value_21, %cs_value_25
  %alu_36 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_37 = icmp ne i64 %alu_33, 0
  %sel_38 = select i1 %sel_cond_37, i64 %alu_35, i64 %alu_36
  %alu_39 = lshr i64 %cs_value_29, 32
  %cmp_lt_41 = icmp ult i64 0, %alu_39
  %alu_40 = zext i1 %cmp_lt_41 to i64
  %alu_42 = lshr i64 %cs_value_29, 32
  %sel_cond_43 = icmp ne i64 %alu_40, 0
  %sel_44 = select i1 %sel_cond_43, i64 %alu_42, i64 1
  %alu_45 = and i64 %sel_44, 31
  %sh_amt_47 = and i64 %alu_45, 63
  %alu_46 = lshr i64 %sel_38, %sh_amt_47
  %cmp_le_49 = icmp ule i64 %alu_32, %alu_46
  %alu_48 = zext i1 %cmp_le_49 to i64
  %cmp_le_51 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_50 = zext i1 %cmp_le_51 to i64
  %alu_52 = sub i64 %cs_value_21, %cs_value_25
  %alu_53 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_54 = icmp ne i64 %alu_50, 0
  %sel_55 = select i1 %sel_cond_54, i64 %alu_52, i64 %alu_53
  %alu_56 = and i64 %cs_value_29, 2147483647
  %cmp_le_58 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_57 = zext i1 %cmp_le_58 to i64
  %alu_59 = sub i64 %cs_value_21, %cs_value_25
  %alu_60 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_61 = icmp ne i64 %alu_57, 0
  %sel_62 = select i1 %sel_cond_61, i64 %alu_59, i64 %alu_60
  %alu_63 = lshr i64 %cs_value_29, 32
  %cmp_lt_65 = icmp ult i64 0, %alu_63
  %alu_64 = zext i1 %cmp_lt_65 to i64
  %alu_66 = lshr i64 %cs_value_29, 32
  %sel_cond_67 = icmp ne i64 %alu_64, 0
  %sel_68 = select i1 %sel_cond_67, i64 %alu_66, i64 1
  %alu_69 = and i64 %sel_68, 31
  %sh_amt_71 = and i64 %alu_69, 63
  %alu_70 = lshr i64 %sel_62, %sh_amt_71
  %alu_72 = sub i64 %alu_56, %alu_70
  %cmp_le_74 = icmp ule i64 %sel_55, %alu_72
  %alu_73 = zext i1 %cmp_le_74 to i64
  %cmp_le_76 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_75 = zext i1 %cmp_le_76 to i64
  %alu_77 = sub i64 %cs_value_21, %cs_value_25
  %alu_78 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_79 = icmp ne i64 %alu_75, 0
  %sel_80 = select i1 %sel_cond_79, i64 %alu_77, i64 %alu_78
  %alu_81 = and i64 %cs_value_29, 2147483647
  %cmp_le_83 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_82 = zext i1 %cmp_le_83 to i64
  %alu_84 = sub i64 %cs_value_21, %cs_value_25
  %alu_85 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_86 = icmp ne i64 %alu_82, 0
  %sel_87 = select i1 %sel_cond_86, i64 %alu_84, i64 %alu_85
  %alu_88 = lshr i64 %cs_value_29, 32
  %cmp_lt_90 = icmp ult i64 0, %alu_88
  %alu_89 = zext i1 %cmp_lt_90 to i64
  %alu_91 = lshr i64 %cs_value_29, 32
  %sel_cond_92 = icmp ne i64 %alu_89, 0
  %sel_93 = select i1 %sel_cond_92, i64 %alu_91, i64 1
  %alu_94 = and i64 %sel_93, 31
  %sh_amt_96 = and i64 %alu_94, 63
  %alu_95 = lshr i64 %sel_87, %sh_amt_96
  %alu_97 = sub i64 %alu_81, %alu_95
  %sel_cond_98 = icmp ne i64 %alu_73, 0
  %sel_99 = select i1 %sel_cond_98, i64 %sel_80, i64 %alu_97
  %sel_cond_100 = icmp ne i64 %alu_48, 0
  %sel_101 = select i1 %sel_cond_100, i64 0, i64 %sel_99
  %alu_102 = and i64 %cs_value_29, 2147483647
  %cmp_le_104 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_103 = zext i1 %cmp_le_104 to i64
  %alu_105 = sub i64 %cs_value_21, %cs_value_25
  %alu_106 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_107 = icmp ne i64 %alu_103, 0
  %sel_108 = select i1 %sel_cond_107, i64 %alu_105, i64 %alu_106
  %alu_109 = lshr i64 %cs_value_29, 32
  %cmp_lt_111 = icmp ult i64 0, %alu_109
  %alu_110 = zext i1 %cmp_lt_111 to i64
  %alu_112 = lshr i64 %cs_value_29, 32
  %sel_cond_113 = icmp ne i64 %alu_110, 0
  %sel_114 = select i1 %sel_cond_113, i64 %alu_112, i64 1
  %alu_115 = and i64 %sel_114, 31
  %sh_amt_117 = and i64 %alu_115, 63
  %alu_116 = lshr i64 %sel_108, %sh_amt_117
  %cmp_le_119 = icmp ule i64 %alu_102, %alu_116
  %alu_118 = zext i1 %cmp_le_119 to i64
  %cmp_le_121 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_120 = zext i1 %cmp_le_121 to i64
  %alu_122 = sub i64 %cs_value_21, %cs_value_25
  %alu_123 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_124 = icmp ne i64 %alu_120, 0
  %sel_125 = select i1 %sel_cond_124, i64 %alu_122, i64 %alu_123
  %alu_126 = and i64 %cs_value_29, 2147483647
  %cmp_le_128 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_127 = zext i1 %cmp_le_128 to i64
  %alu_129 = sub i64 %cs_value_21, %cs_value_25
  %alu_130 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_131 = icmp ne i64 %alu_127, 0
  %sel_132 = select i1 %sel_cond_131, i64 %alu_129, i64 %alu_130
  %alu_133 = lshr i64 %cs_value_29, 32
  %cmp_lt_135 = icmp ult i64 0, %alu_133
  %alu_134 = zext i1 %cmp_lt_135 to i64
  %alu_136 = lshr i64 %cs_value_29, 32
  %sel_cond_137 = icmp ne i64 %alu_134, 0
  %sel_138 = select i1 %sel_cond_137, i64 %alu_136, i64 1
  %alu_139 = and i64 %sel_138, 31
  %sh_amt_141 = and i64 %alu_139, 63
  %alu_140 = lshr i64 %sel_132, %sh_amt_141
  %alu_142 = sub i64 %alu_126, %alu_140
  %cmp_le_144 = icmp ule i64 %sel_125, %alu_142
  %alu_143 = zext i1 %cmp_le_144 to i64
  %cmp_le_146 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_145 = zext i1 %cmp_le_146 to i64
  %alu_147 = sub i64 %cs_value_21, %cs_value_25
  %alu_148 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_149 = icmp ne i64 %alu_145, 0
  %sel_150 = select i1 %sel_cond_149, i64 %alu_147, i64 %alu_148
  %alu_151 = and i64 %cs_value_29, 2147483647
  %cmp_le_153 = icmp ule i64 %cs_value_25, %cs_value_21
  %alu_152 = zext i1 %cmp_le_153 to i64
  %alu_154 = sub i64 %cs_value_21, %cs_value_25
  %alu_155 = sub i64 %cs_value_25, %cs_value_21
  %sel_cond_156 = icmp ne i64 %alu_152, 0
  %sel_157 = select i1 %sel_cond_156, i64 %alu_154, i64 %alu_155
  %alu_158 = lshr i64 %cs_value_29, 32
  %cmp_lt_160 = icmp ult i64 0, %alu_158
  %alu_159 = zext i1 %cmp_lt_160 to i64
  %alu_161 = lshr i64 %cs_value_29, 32
  %sel_cond_162 = icmp ne i64 %alu_159, 0
  %sel_163 = select i1 %sel_cond_162, i64 %alu_161, i64 1
  %alu_164 = and i64 %sel_163, 31
  %sh_amt_166 = and i64 %alu_164, 63
  %alu_165 = lshr i64 %sel_157, %sh_amt_166
  %alu_167 = sub i64 %alu_151, %alu_165
  %sel_cond_168 = icmp ne i64 %alu_143, 0
  %sel_169 = select i1 %sel_cond_168, i64 %sel_150, i64 %alu_167
  %sel_cond_170 = icmp ne i64 %alu_118, 0
  %sel_171 = select i1 %sel_cond_170, i64 0, i64 %sel_169
  %alu_172 = sub i64 0, %sel_171
  %sel_cond_173 = icmp ne i64 %alu_30, 0
  %sel_174 = select i1 %sel_cond_173, i64 %sel_101, i64 %alu_172
  %p_out_175 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sel_174, ptr %p_out_175, align 8
  %par_iv_next_176 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_176, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_177 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_177
}

; LNIRDecl: down2x2_fused_eq_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @down2x2_fused_eq_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1, ptr noalias noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca ptr, align 8
  store ptr null, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca ptr, align 8
  store ptr null, ptr %slot_v4, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  store ptr %arg_v2, ptr %slot_v2, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v4, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %ldp_26 = load ptr, ptr %slot_v2, align 8
  %cs_ptr_27 = getelementptr inbounds i64, ptr %ldp_26, i64 3
  %cs_at_28 = getelementptr inbounds i64, ptr %cs_ptr_27, i64 %par_iv_14
  %cs_value_29 = load i64, ptr %cs_at_28, align 8
  %alu_30 = add i64 %cs_value_21, %cs_value_25
  %alu_31 = add i64 %alu_30, 2
  %alu_32 = lshr i64 %alu_31, 2
  %alu_33 = sub i64 %alu_32, 128
  %fma_mul_34 = mul i64 %alu_33, %cs_value_29
  %fma_add_35 = add i64 %fma_mul_34, 128
  %alu_36 = shl i64 %fma_add_35, 32
  %alu_37 = ashr i64 %alu_36, 32
  %alu_38 = ashr i64 %alu_37, 8
  %alu_39 = add i64 %alu_38, 128
  %p_out_40 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_39, ptr %p_out_40, align 8
  %par_iv_next_41 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_41, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_42 = load ptr, ptr %slot_v4, align 8
  ret ptr %ldp_42
}

; LNIRDecl: down2x2_fused_brightness_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @down2x2_fused_brightness_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %alu_26 = add i64 %cs_value_21, %cs_value_25
  %alu_27 = shl i64 %alu_26, 32
  %alu_28 = ashr i64 %alu_27, 32
  %cmp_le_30 = icmp ule i64 %alu_28, 255
  %alu_29 = zext i1 %cmp_le_30 to i64
  %alu_31 = add i64 %cs_value_21, %cs_value_25
  %alu_32 = shl i64 %alu_31, 32
  %alu_33 = ashr i64 %alu_32, 32
  %alu_34 = add i64 %cs_value_21, %cs_value_25
  %alu_35 = shl i64 %alu_34, 32
  %alu_36 = ashr i64 %alu_35, 32
  %alu_37 = lshr i64 %alu_36, 63
  %sel_cond_38 = icmp ne i64 %alu_37, 0
  %sel_39 = select i1 %sel_cond_38, i64 0, i64 255
  %sel_cond_40 = icmp ne i64 %alu_29, 0
  %sel_41 = select i1 %sel_cond_40, i64 %alu_33, i64 %sel_39
  %p_out_42 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sel_41, ptr %p_out_42, align 8
  %par_iv_next_43 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_43, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_44 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_44
}

; LNIRDecl: yuv420p_studio_range_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @yuv420p_studio_range_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %alu_26 = and i64 %cs_value_25, 1
  %cmp_lt_28 = icmp ult i64 %cs_value_21, 16
  %alu_27 = zext i1 %cmp_lt_28 to i64
  %cmp_lt_30 = icmp ult i64 240, %cs_value_21
  %alu_29 = zext i1 %cmp_lt_30 to i64
  %sel_cond_31 = icmp ne i64 %alu_29, 0
  %sel_32 = select i1 %sel_cond_31, i64 240, i64 %cs_value_21
  %sel_cond_33 = icmp ne i64 %alu_27, 0
  %sel_34 = select i1 %sel_cond_33, i64 16, i64 %sel_32
  %cmp_lt_36 = icmp ult i64 %cs_value_21, 16
  %alu_35 = zext i1 %cmp_lt_36 to i64
  %cmp_lt_38 = icmp ult i64 235, %cs_value_21
  %alu_37 = zext i1 %cmp_lt_38 to i64
  %sel_cond_39 = icmp ne i64 %alu_37, 0
  %sel_40 = select i1 %sel_cond_39, i64 235, i64 %cs_value_21
  %sel_cond_41 = icmp ne i64 %alu_35, 0
  %sel_42 = select i1 %sel_cond_41, i64 16, i64 %sel_40
  %sel_cond_43 = icmp ne i64 %alu_26, 0
  %sel_44 = select i1 %sel_cond_43, i64 %sel_34, i64 %sel_42
  %p_out_45 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %sel_44, ptr %p_out_45, align 8
  %par_iv_next_46 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_46, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_47 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_47
}

; LNIRDecl: bt2020_to_bt709_uv_simd (assurance=VerifiedKernelProof, isGpuCand=true)
define dso_local ptr @bt2020_to_bt709_uv_simd(ptr noalias noundef %arg_v0, ptr noalias noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca ptr, align 8
  store ptr null, ptr %slot_v0, align 8
  %slot_v1 = alloca ptr, align 8
  store ptr null, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca ptr, align 8
  store ptr null, ptr %slot_v3, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store ptr %arg_v0, ptr %slot_v0, align 8
  store ptr %arg_v1, ptr %slot_v1, align 8
  %ldp_0 = load ptr, ptr %slot_v0, align 8
  %sz_ptr_1 = getelementptr inbounds i64, ptr %ldp_0, i64 1
  %sz_val_2 = load i64, ptr %sz_ptr_1, align 8
  store i64 %sz_val_2, ptr %slot_v2, align 8
  %ld_3 = load i64, ptr %slot_v2, align 8
  %ldp_4 = load ptr, ptr %slot_v0, align 8
  %ldp_5 = load ptr, ptr %slot_v1, align 8
  ; certified chunk-partition & exclusive output invariant: leannative_verify_parfor_chunk_partition
  %par_out_6 = call ptr @lean_native_ensure_exclusive(ptr %ldp_4)
  store ptr %par_out_6, ptr %slot_v3, align 8
  %par_out_data_7 = getelementptr inbounds i64, ptr %par_out_6, i64 3
  %par_in0_data_8 = getelementptr inbounds i64, ptr %ldp_4, i64 3
  %par_in1_data_9 = getelementptr inbounds i64, ptr %ldp_5, i64 3
  %par_iv_slot_13 = alloca i64, align 8
  store i64 0, ptr %par_iv_slot_13, align 8
  br label %par_cond_10
par_cond_10:
  %par_iv_14 = load i64, ptr %par_iv_slot_13, align 8
  %par_cmp_15 = icmp ult i64 %par_iv_14, %ld_3
  br i1 %par_cmp_15, label %par_body_11, label %par_exit_12
par_body_11:
  %p_in0_16 = getelementptr inbounds i64, ptr %par_in0_data_8, i64 %par_iv_14
  %v_in0_17 = load i64, ptr %p_in0_16, align 8
  %ldp_18 = load ptr, ptr %slot_v0, align 8
  %cs_ptr_19 = getelementptr inbounds i64, ptr %ldp_18, i64 3
  %cs_at_20 = getelementptr inbounds i64, ptr %cs_ptr_19, i64 %par_iv_14
  %cs_value_21 = load i64, ptr %cs_at_20, align 8
  %ldp_22 = load ptr, ptr %slot_v1, align 8
  %cs_ptr_23 = getelementptr inbounds i64, ptr %ldp_22, i64 3
  %cs_at_24 = getelementptr inbounds i64, ptr %cs_ptr_23, i64 %par_iv_14
  %cs_value_25 = load i64, ptr %cs_at_24, align 8
  %alu_26 = sub i64 %cs_value_21, 128
  %alu_27 = sub i64 %cs_value_25, 128
  %alu_28 = mul i64 %alu_27, 2743
  %fma_mul_29 = mul i64 %alu_26, 30
  %fma_add_30 = add i64 %fma_mul_29, %alu_28
  %alu_31 = add i64 %fma_add_30, 512
  %alu_32 = ashr i64 %alu_31, 10
  %alu_33 = add i64 %alu_32, 128
  %cmp_le_35 = icmp ule i64 %alu_33, 255
  %alu_34 = zext i1 %cmp_le_35 to i64
  %alu_36 = sub i64 %cs_value_21, 128
  %alu_37 = sub i64 %cs_value_25, 128
  %alu_38 = mul i64 %alu_37, 2743
  %fma_mul_39 = mul i64 %alu_36, 30
  %fma_add_40 = add i64 %fma_mul_39, %alu_38
  %alu_41 = add i64 %fma_add_40, 512
  %alu_42 = ashr i64 %alu_41, 10
  %alu_43 = add i64 %alu_42, 128
  %alu_44 = sub i64 %cs_value_21, 128
  %alu_45 = sub i64 %cs_value_25, 128
  %alu_46 = mul i64 %alu_45, 2743
  %fma_mul_47 = mul i64 %alu_44, 30
  %fma_add_48 = add i64 %fma_mul_47, %alu_46
  %alu_49 = add i64 %fma_add_48, 512
  %alu_50 = ashr i64 %alu_49, 10
  %alu_51 = add i64 %alu_50, 128
  %alu_52 = lshr i64 %alu_51, 63
  %sel_cond_53 = icmp ne i64 %alu_52, 0
  %sel_54 = select i1 %sel_cond_53, i64 0, i64 255
  %sel_cond_55 = icmp ne i64 %alu_34, 0
  %sel_56 = select i1 %sel_cond_55, i64 %alu_43, i64 %sel_54
  %alu_57 = shl i64 %sel_56, 8
  %alu_58 = sub i64 %cs_value_21, 128
  %alu_59 = sub i64 %cs_value_25, 128
  %alu_60 = mul i64 %alu_59, 330
  %fma_mul_61 = mul i64 %alu_58, 2341
  %fma_add_62 = add i64 %fma_mul_61, %alu_60
  %alu_63 = add i64 %fma_add_62, 512
  %alu_64 = ashr i64 %alu_63, 10
  %alu_65 = add i64 %alu_64, 128
  %cmp_le_67 = icmp ule i64 %alu_65, 255
  %alu_66 = zext i1 %cmp_le_67 to i64
  %alu_68 = sub i64 %cs_value_21, 128
  %alu_69 = sub i64 %cs_value_25, 128
  %alu_70 = mul i64 %alu_69, 330
  %fma_mul_71 = mul i64 %alu_68, 2341
  %fma_add_72 = add i64 %fma_mul_71, %alu_70
  %alu_73 = add i64 %fma_add_72, 512
  %alu_74 = ashr i64 %alu_73, 10
  %alu_75 = add i64 %alu_74, 128
  %alu_76 = sub i64 %cs_value_21, 128
  %alu_77 = sub i64 %cs_value_25, 128
  %alu_78 = mul i64 %alu_77, 330
  %fma_mul_79 = mul i64 %alu_76, 2341
  %fma_add_80 = add i64 %fma_mul_79, %alu_78
  %alu_81 = add i64 %fma_add_80, 512
  %alu_82 = ashr i64 %alu_81, 10
  %alu_83 = add i64 %alu_82, 128
  %alu_84 = lshr i64 %alu_83, 63
  %sel_cond_85 = icmp ne i64 %alu_84, 0
  %sel_86 = select i1 %sel_cond_85, i64 0, i64 255
  %sel_cond_87 = icmp ne i64 %alu_66, 0
  %sel_88 = select i1 %sel_cond_87, i64 %alu_75, i64 %sel_86
  %alu_89 = or i64 %alu_57, %sel_88
  %p_out_90 = getelementptr inbounds i64, ptr %par_out_data_7, i64 %par_iv_14
  store i64 %alu_89, ptr %p_out_90, align 8
  %par_iv_next_91 = add nuw nsw i64 %par_iv_14, 1
  store i64 %par_iv_next_91, ptr %par_iv_slot_13, align 8
  br label %par_cond_10, !llvm.loop !0
par_exit_12:
  %ldp_92 = load ptr, ptr %slot_v3, align 8
  ret ptr %ldp_92
}

; LNIRDecl: lnir_px_down2x2 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_down2x2(i64 noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %alu_1 = add i64 %ld_0, 2
  %alu_2 = lshr i64 %alu_1, 2
  store i64 %alu_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  ret i64 %ld_3
}

; LNIRDecl: lnir_px_down2x2_fused_eq_u8 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_down2x2_fused_eq_u8(i64 noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %alu_1 = add i64 %ld_0, 2
  %alu_2 = lshr i64 %alu_1, 2
  store i64 %alu_2, ptr %slot_v3, align 8
  %ld_3 = load i64, ptr %slot_v3, align 8
  %alu_4 = sub i64 %ld_3, 128
  store i64 %alu_4, ptr %slot_v4, align 8
  %ld_5 = load i64, ptr %slot_v4, align 8
  %ld_6 = load i64, ptr %slot_v1, align 8
  %alu_7 = mul i64 %ld_5, %ld_6
  %alu_8 = add i64 %alu_7, 128
  %alu_9 = shl i64 %alu_8, 32
  %alu_10 = ashr i64 %alu_9, 32
  store i64 %alu_10, ptr %slot_v5, align 8
  %ld_11 = load i64, ptr %slot_v5, align 8
  %alu_12 = ashr i64 %ld_11, 8
  store i64 %alu_12, ptr %slot_v6, align 8
  %ld_13 = load i64, ptr %slot_v6, align 8
  %alu_14 = add i64 %ld_13, 128
  %ld_15 = load i64, ptr %slot_v2, align 8
  %alu_16 = add i64 %alu_14, %ld_15
  %alu_17 = shl i64 %alu_16, 32
  %alu_18 = ashr i64 %alu_17, 32
  store i64 %alu_18, ptr %slot_v7, align 8
  %ld_19 = load i64, ptr %slot_v7, align 8
  %cmp_le_21 = icmp ule i64 %ld_19, 255
  %alu_20 = zext i1 %cmp_le_21 to i64
  %ld_22 = load i64, ptr %slot_v7, align 8
  %ld_23 = load i64, ptr %slot_v7, align 8
  %alu_24 = lshr i64 %ld_23, 63
  %sel_cond_25 = icmp ne i64 %alu_24, 0
  %sel_26 = select i1 %sel_cond_25, i64 0, i64 255
  %sel_cond_27 = icmp ne i64 %alu_20, 0
  %sel_28 = select i1 %sel_cond_27, i64 %ld_22, i64 %sel_26
  store i64 %sel_28, ptr %slot_v8, align 8
  %ld_29 = load i64, ptr %slot_v8, align 8
  ret i64 %ld_29
}

; LNIRDecl: lnir_px_down3x3_u8 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_down3x3_u8(i64 noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %alu_1 = add i64 %ld_0, 4
  %alu_2 = mul i64 %alu_1, 7282
  %alu_3 = lshr i64 %alu_2, 16
  store i64 %alu_3, ptr %slot_v1, align 8
  %ld_4 = load i64, ptr %slot_v1, align 8
  ret i64 %ld_4
}

; LNIRDecl: lnir_px_down3x3_u16 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_down3x3_u16(i64 noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %alu_1 = add i64 %ld_0, 4
  %alu_2 = udiv i64 %alu_1, 9
  store i64 %alu_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  ret i64 %ld_3
}

; LNIRDecl: lnir_px_down3to2_u8 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_down3to2_u8(i64 noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2, i64 noundef %arg_v3, i64 noundef %arg_v4, i64 noundef %arg_v5) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  %slot_v9 = alloca i64, align 8
  store i64 0, ptr %slot_v9, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  store i64 %arg_v3, ptr %slot_v3, align 8
  store i64 %arg_v4, ptr %slot_v4, align 8
  store i64 %arg_v5, ptr %slot_v5, align 8
  %ld_0 = load i64, ptr %slot_v4, align 8
  %alu_1 = and i64 %ld_0, 1
  %ld_2 = load i64, ptr %slot_v0, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  %alu_4 = shl i64 %ld_3, 1
  %alu_5 = add i64 %ld_2, %alu_4
  %ld_6 = load i64, ptr %slot_v0, align 8
  %alu_7 = shl i64 %ld_6, 1
  %ld_8 = load i64, ptr %slot_v1, align 8
  %alu_9 = add i64 %alu_7, %ld_8
  %sel_cond_10 = icmp ne i64 %alu_1, 0
  %sel_11 = select i1 %sel_cond_10, i64 %alu_5, i64 %alu_9
  store i64 %sel_11, ptr %slot_v6, align 8
  %ld_12 = load i64, ptr %slot_v4, align 8
  %alu_13 = and i64 %ld_12, 1
  %ld_14 = load i64, ptr %slot_v2, align 8
  %ld_15 = load i64, ptr %slot_v3, align 8
  %alu_16 = shl i64 %ld_15, 1
  %alu_17 = add i64 %ld_14, %alu_16
  %ld_18 = load i64, ptr %slot_v2, align 8
  %alu_19 = shl i64 %ld_18, 1
  %ld_20 = load i64, ptr %slot_v3, align 8
  %alu_21 = add i64 %alu_19, %ld_20
  %sel_cond_22 = icmp ne i64 %alu_13, 0
  %sel_23 = select i1 %sel_cond_22, i64 %alu_17, i64 %alu_21
  store i64 %sel_23, ptr %slot_v7, align 8
  %ld_24 = load i64, ptr %slot_v5, align 8
  %alu_25 = and i64 %ld_24, 1
  %ld_26 = load i64, ptr %slot_v6, align 8
  %ld_27 = load i64, ptr %slot_v7, align 8
  %alu_28 = shl i64 %ld_27, 1
  %alu_29 = add i64 %ld_26, %alu_28
  %ld_30 = load i64, ptr %slot_v6, align 8
  %alu_31 = shl i64 %ld_30, 1
  %ld_32 = load i64, ptr %slot_v7, align 8
  %alu_33 = add i64 %alu_31, %ld_32
  %sel_cond_34 = icmp ne i64 %alu_25, 0
  %sel_35 = select i1 %sel_cond_34, i64 %alu_29, i64 %alu_33
  store i64 %sel_35, ptr %slot_v8, align 8
  %ld_36 = load i64, ptr %slot_v8, align 8
  %alu_37 = add i64 %ld_36, 4
  %alu_38 = mul i64 %alu_37, 7282
  %alu_39 = lshr i64 %alu_38, 16
  store i64 %alu_39, ptr %slot_v9, align 8
  %ld_40 = load i64, ptr %slot_v9, align 8
  ret i64 %ld_40
}

; LNIRDecl: lnir_px_down3to2_u16_clamp10 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_down3to2_u16_clamp10(i64 noundef %arg_v0, i64 noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %ld_1 = load i64, ptr %slot_v1, align 8
  %alu_2 = add i64 %ld_0, %ld_1
  %alu_3 = add i64 %alu_2, 2
  %alu_4 = lshr i64 %alu_3, 2
  store i64 %alu_4, ptr %slot_v2, align 8
  %ld_5 = load i64, ptr %slot_v2, align 8
  %cmp_lt_7 = icmp ult i64 1023, %ld_5
  %alu_6 = zext i1 %cmp_lt_7 to i64
  %ld_8 = load i64, ptr %slot_v2, align 8
  %sel_cond_9 = icmp ne i64 %alu_6, 0
  %sel_10 = select i1 %sel_cond_9, i64 1023, i64 %ld_8
  store i64 %sel_10, ptr %slot_v3, align 8
  %ld_11 = load i64, ptr %slot_v3, align 8
  ret i64 %ld_11
}

; LNIRDecl: lnir_px_av1_cdef_tap (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_av1_cdef_tap(i64 noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2, i64 noundef %arg_v3) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  %slot_v9 = alloca i64, align 8
  store i64 0, ptr %slot_v9, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  store i64 %arg_v3, ptr %slot_v3, align 8
  %ld_0 = load i64, ptr %slot_v2, align 8
  %alu_1 = and i64 %ld_0, 2147483647
  store i64 %alu_1, ptr %slot_v4, align 8
  %ld_2 = load i64, ptr %slot_v3, align 8
  %alu_3 = and i64 %ld_2, 4294967295
  store i64 %alu_3, ptr %slot_v5, align 8
  %ld_4 = load i64, ptr %slot_v5, align 8
  %cmp_lt_6 = icmp ult i64 0, %ld_4
  %alu_5 = zext i1 %cmp_lt_6 to i64
  %ld_7 = load i64, ptr %slot_v5, align 8
  %sel_cond_8 = icmp ne i64 %alu_5, 0
  %sel_9 = select i1 %sel_cond_8, i64 %ld_7, i64 1
  %alu_10 = and i64 %sel_9, 31
  store i64 %alu_10, ptr %slot_v6, align 8
  %ld_11 = load i64, ptr %slot_v1, align 8
  %ld_12 = load i64, ptr %slot_v0, align 8
  %cmp_le_14 = icmp ule i64 %ld_11, %ld_12
  %alu_13 = zext i1 %cmp_le_14 to i64
  %ld_15 = load i64, ptr %slot_v0, align 8
  %ld_16 = load i64, ptr %slot_v1, align 8
  %alu_17 = sub i64 %ld_15, %ld_16
  %ld_18 = load i64, ptr %slot_v1, align 8
  %ld_19 = load i64, ptr %slot_v0, align 8
  %alu_20 = sub i64 %ld_18, %ld_19
  %sel_cond_21 = icmp ne i64 %alu_13, 0
  %sel_22 = select i1 %sel_cond_21, i64 %alu_17, i64 %alu_20
  store i64 %sel_22, ptr %slot_v7, align 8
  %ld_23 = load i64, ptr %slot_v7, align 8
  %ld_24 = load i64, ptr %slot_v6, align 8
  %sh_amt_26 = and i64 %ld_24, 63
  %alu_25 = lshr i64 %ld_23, %sh_amt_26
  store i64 %alu_25, ptr %slot_v8, align 8
  %ld_27 = load i64, ptr %slot_v4, align 8
  %ld_28 = load i64, ptr %slot_v8, align 8
  %cmp_le_30 = icmp ule i64 %ld_27, %ld_28
  %alu_29 = zext i1 %cmp_le_30 to i64
  %ld_31 = load i64, ptr %slot_v7, align 8
  %ld_32 = load i64, ptr %slot_v4, align 8
  %ld_33 = load i64, ptr %slot_v8, align 8
  %alu_34 = sub i64 %ld_32, %ld_33
  %cmp_le_36 = icmp ule i64 %ld_31, %alu_34
  %alu_35 = zext i1 %cmp_le_36 to i64
  %ld_37 = load i64, ptr %slot_v7, align 8
  %ld_38 = load i64, ptr %slot_v4, align 8
  %ld_39 = load i64, ptr %slot_v8, align 8
  %alu_40 = sub i64 %ld_38, %ld_39
  %sel_cond_41 = icmp ne i64 %alu_35, 0
  %sel_42 = select i1 %sel_cond_41, i64 %ld_37, i64 %alu_40
  %sel_cond_43 = icmp ne i64 %alu_29, 0
  %sel_44 = select i1 %sel_cond_43, i64 0, i64 %sel_42
  store i64 %sel_44, ptr %slot_v9, align 8
  %ld_45 = load i64, ptr %slot_v1, align 8
  %ld_46 = load i64, ptr %slot_v0, align 8
  %cmp_le_48 = icmp ule i64 %ld_45, %ld_46
  %alu_47 = zext i1 %cmp_le_48 to i64
  %ld_49 = load i64, ptr %slot_v9, align 8
  %ld_50 = load i64, ptr %slot_v9, align 8
  %alu_51 = sub i64 0, %ld_50
  %sel_cond_52 = icmp ne i64 %alu_47, 0
  %sel_53 = select i1 %sel_cond_52, i64 %ld_49, i64 %alu_51
  store i64 %sel_53, ptr %slot_v10, align 8
  %ld_54 = load i64, ptr %slot_v10, align 8
  ret i64 %ld_54
}

; LNIRDecl: lnir_px_av1_cdef_filter4_u8 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_av1_cdef_filter4_u8(i64 noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2, i64 noundef %arg_v3, i64 noundef %arg_v4) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  store i64 %arg_v3, ptr %slot_v3, align 8
  store i64 %arg_v4, ptr %slot_v4, align 8
  %ld_0 = load i64, ptr %slot_v1, align 8
  %ld_1 = load i64, ptr %slot_v2, align 8
  %alu_2 = add i64 %ld_0, %ld_1
  %ld_3 = load i64, ptr %slot_v3, align 8
  %ld_4 = load i64, ptr %slot_v4, align 8
  %alu_5 = add i64 %ld_3, %ld_4
  %alu_6 = add i64 %alu_2, %alu_5
  store i64 %alu_6, ptr %slot_v5, align 8
  %ld_7 = load i64, ptr %slot_v5, align 8
  %alu_8 = add i64 %ld_7, 2
  %alu_9 = ashr i64 %alu_8, 2
  store i64 %alu_9, ptr %slot_v6, align 8
  %ld_10 = load i64, ptr %slot_v0, align 8
  %ld_11 = load i64, ptr %slot_v6, align 8
  %alu_12 = add i64 %ld_10, %ld_11
  store i64 %alu_12, ptr %slot_v7, align 8
  %ld_13 = load i64, ptr %slot_v7, align 8
  %cmp_le_15 = icmp ule i64 %ld_13, 255
  %alu_14 = zext i1 %cmp_le_15 to i64
  %ld_16 = load i64, ptr %slot_v7, align 8
  %ld_17 = load i64, ptr %slot_v7, align 8
  %alu_18 = lshr i64 %ld_17, 63
  %sel_cond_19 = icmp ne i64 %alu_18, 0
  %sel_20 = select i1 %sel_cond_19, i64 0, i64 255
  %sel_cond_21 = icmp ne i64 %alu_14, 0
  %sel_22 = select i1 %sel_cond_21, i64 %ld_16, i64 %sel_20
  store i64 %sel_22, ptr %slot_v8, align 8
  %ld_23 = load i64, ptr %slot_v8, align 8
  ret i64 %ld_23
}

; LNIRDecl: lnir_px_bilinear_q8 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_bilinear_q8(i64 noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2, i64 noundef %arg_v3, i64 noundef %arg_v4, i64 noundef %arg_v5) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  %slot_v9 = alloca i64, align 8
  store i64 0, ptr %slot_v9, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  store i64 %arg_v3, ptr %slot_v3, align 8
  store i64 %arg_v4, ptr %slot_v4, align 8
  store i64 %arg_v5, ptr %slot_v5, align 8
  %ld_0 = load i64, ptr %slot_v4, align 8
  %alu_1 = sub i64 256, %ld_0
  store i64 %alu_1, ptr %slot_v6, align 8
  %ld_2 = load i64, ptr %slot_v5, align 8
  %alu_3 = sub i64 256, %ld_2
  store i64 %alu_3, ptr %slot_v7, align 8
  %ld_4 = load i64, ptr %slot_v0, align 8
  %ld_5 = load i64, ptr %slot_v6, align 8
  %alu_6 = mul i64 %ld_4, %ld_5
  %ld_7 = load i64, ptr %slot_v1, align 8
  %ld_8 = load i64, ptr %slot_v4, align 8
  %alu_9 = mul i64 %ld_7, %ld_8
  %alu_10 = add i64 %alu_6, %alu_9
  store i64 %alu_10, ptr %slot_v8, align 8
  %ld_11 = load i64, ptr %slot_v2, align 8
  %ld_12 = load i64, ptr %slot_v6, align 8
  %alu_13 = mul i64 %ld_11, %ld_12
  %ld_14 = load i64, ptr %slot_v3, align 8
  %ld_15 = load i64, ptr %slot_v4, align 8
  %alu_16 = mul i64 %ld_14, %ld_15
  %alu_17 = add i64 %alu_13, %alu_16
  store i64 %alu_17, ptr %slot_v9, align 8
  %ld_18 = load i64, ptr %slot_v8, align 8
  %ld_19 = load i64, ptr %slot_v7, align 8
  %alu_20 = mul i64 %ld_18, %ld_19
  %ld_21 = load i64, ptr %slot_v9, align 8
  %ld_22 = load i64, ptr %slot_v5, align 8
  %alu_23 = mul i64 %ld_21, %ld_22
  %alu_24 = add i64 %alu_20, %alu_23
  %alu_25 = add i64 %alu_24, 32768
  %alu_26 = lshr i64 %alu_25, 16
  store i64 %alu_26, ptr %slot_v10, align 8
  %ld_27 = load i64, ptr %slot_v10, align 8
  ret i64 %ld_27
}

; LNIRDecl: lnir_px_bilinear_q8_clamp10 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_bilinear_q8_clamp10(i64 noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2, i64 noundef %arg_v3, i64 noundef %arg_v4, i64 noundef %arg_v5) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  %slot_v9 = alloca i64, align 8
  store i64 0, ptr %slot_v9, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  %slot_v11 = alloca i64, align 8
  store i64 0, ptr %slot_v11, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  store i64 %arg_v3, ptr %slot_v3, align 8
  store i64 %arg_v4, ptr %slot_v4, align 8
  store i64 %arg_v5, ptr %slot_v5, align 8
  %ld_0 = load i64, ptr %slot_v4, align 8
  %alu_1 = sub i64 256, %ld_0
  store i64 %alu_1, ptr %slot_v6, align 8
  %ld_2 = load i64, ptr %slot_v5, align 8
  %alu_3 = sub i64 256, %ld_2
  store i64 %alu_3, ptr %slot_v7, align 8
  %ld_4 = load i64, ptr %slot_v0, align 8
  %ld_5 = load i64, ptr %slot_v6, align 8
  %alu_6 = mul i64 %ld_4, %ld_5
  %ld_7 = load i64, ptr %slot_v1, align 8
  %ld_8 = load i64, ptr %slot_v4, align 8
  %alu_9 = mul i64 %ld_7, %ld_8
  %alu_10 = add i64 %alu_6, %alu_9
  store i64 %alu_10, ptr %slot_v8, align 8
  %ld_11 = load i64, ptr %slot_v2, align 8
  %ld_12 = load i64, ptr %slot_v6, align 8
  %alu_13 = mul i64 %ld_11, %ld_12
  %ld_14 = load i64, ptr %slot_v3, align 8
  %ld_15 = load i64, ptr %slot_v4, align 8
  %alu_16 = mul i64 %ld_14, %ld_15
  %alu_17 = add i64 %alu_13, %alu_16
  store i64 %alu_17, ptr %slot_v9, align 8
  %ld_18 = load i64, ptr %slot_v8, align 8
  %ld_19 = load i64, ptr %slot_v7, align 8
  %alu_20 = mul i64 %ld_18, %ld_19
  %ld_21 = load i64, ptr %slot_v9, align 8
  %ld_22 = load i64, ptr %slot_v5, align 8
  %alu_23 = mul i64 %ld_21, %ld_22
  %alu_24 = add i64 %alu_20, %alu_23
  %alu_25 = add i64 %alu_24, 32768
  %alu_26 = lshr i64 %alu_25, 16
  store i64 %alu_26, ptr %slot_v10, align 8
  %ld_27 = load i64, ptr %slot_v10, align 8
  %cmp_lt_29 = icmp ult i64 1023, %ld_27
  %alu_28 = zext i1 %cmp_lt_29 to i64
  %ld_30 = load i64, ptr %slot_v10, align 8
  %sel_cond_31 = icmp ne i64 %alu_28, 0
  %sel_32 = select i1 %sel_cond_31, i64 1023, i64 %ld_30
  store i64 %sel_32, ptr %slot_v11, align 8
  %ld_33 = load i64, ptr %slot_v11, align 8
  ret i64 %ld_33
}

; LNIRDecl: lnir_px_extract_u16le_msb8 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_extract_u16le_msb8(i64 noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %alu_1 = lshr i64 %ld_0, 2
  %alu_2 = and i64 %alu_1, 255
  store i64 %alu_2, ptr %slot_v1, align 8
  %ld_3 = load i64, ptr %slot_v1, align 8
  ret i64 %ld_3
}

; LNIRDecl: lnir_px_u16le_to_u10 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_u16le_to_u10(i64 noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %alu_1 = lshr i64 %ld_0, 2
  store i64 %alu_1, ptr %slot_v1, align 8
  %ld_2 = load i64, ptr %slot_v1, align 8
  ret i64 %ld_2
}

; LNIRDecl: lnir_px_luma_stats_pack (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_luma_stats_pack(i64 noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  %ld_0 = load i64, ptr %slot_v2, align 8
  %cmp_lt_2 = icmp ult i64 0, %ld_0
  %alu_1 = zext i1 %cmp_lt_2 to i64
  %ld_3 = load i64, ptr %slot_v0, align 8
  %ld_4 = load i64, ptr %slot_v2, align 8
  %div_z_7 = icmp eq i64 %ld_4, 0
  %div_rhs_6 = select i1 %div_z_7, i64 1, i64 %ld_4
  %alu_5 = udiv i64 %ld_3, %div_rhs_6
  %sel_cond_8 = icmp ne i64 %alu_1, 0
  %sel_9 = select i1 %sel_cond_8, i64 %alu_5, i64 0
  store i64 %sel_9, ptr %slot_v3, align 8
  %ld_10 = load i64, ptr %slot_v2, align 8
  %cmp_lt_12 = icmp ult i64 0, %ld_10
  %alu_11 = zext i1 %cmp_lt_12 to i64
  %ld_13 = load i64, ptr %slot_v1, align 8
  %ld_14 = load i64, ptr %slot_v2, align 8
  %div_z_17 = icmp eq i64 %ld_14, 0
  %div_rhs_16 = select i1 %div_z_17, i64 1, i64 %ld_14
  %alu_15 = udiv i64 %ld_13, %div_rhs_16
  %sel_cond_18 = icmp ne i64 %alu_11, 0
  %sel_19 = select i1 %sel_cond_18, i64 %alu_15, i64 0
  store i64 %sel_19, ptr %slot_v4, align 8
  %ld_20 = load i64, ptr %slot_v3, align 8
  %ld_21 = load i64, ptr %slot_v3, align 8
  %alu_22 = mul i64 %ld_20, %ld_21
  store i64 %alu_22, ptr %slot_v5, align 8
  %ld_23 = load i64, ptr %slot_v5, align 8
  %ld_24 = load i64, ptr %slot_v4, align 8
  %cmp_lt_26 = icmp ult i64 %ld_23, %ld_24
  %alu_25 = zext i1 %cmp_lt_26 to i64
  %ld_27 = load i64, ptr %slot_v4, align 8
  %ld_28 = load i64, ptr %slot_v5, align 8
  %alu_29 = sub i64 %ld_27, %ld_28
  %sel_cond_30 = icmp ne i64 %alu_25, 0
  %sel_31 = select i1 %sel_cond_30, i64 %alu_29, i64 0
  store i64 %sel_31, ptr %slot_v6, align 8
  %ld_32 = load i64, ptr %slot_v6, align 8
  %alu_33 = shl i64 %ld_32, 32
  %ld_34 = load i64, ptr %slot_v3, align 8
  %alu_35 = and i64 %ld_34, 4294967295
  %alu_36 = or i64 %alu_33, %alu_35
  store i64 %alu_36, ptr %slot_v7, align 8
  %ld_37 = load i64, ptr %slot_v7, align 8
  ret i64 %ld_37
}

; LNIRDecl: lnir_px_luma_acceptance_accum (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_luma_acceptance_accum(i64 noundef %arg_v0, i64 noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  %ld_0 = load i64, ptr %slot_v1, align 8
  %ld_1 = load i64, ptr %slot_v0, align 8
  %cmp_le_3 = icmp ule i64 %ld_0, %ld_1
  %alu_2 = zext i1 %cmp_le_3 to i64
  %ld_4 = load i64, ptr %slot_v0, align 8
  %ld_5 = load i64, ptr %slot_v1, align 8
  %alu_6 = sub i64 %ld_4, %ld_5
  %ld_7 = load i64, ptr %slot_v1, align 8
  %ld_8 = load i64, ptr %slot_v0, align 8
  %alu_9 = sub i64 %ld_7, %ld_8
  %sel_cond_10 = icmp ne i64 %alu_2, 0
  %sel_11 = select i1 %sel_cond_10, i64 %alu_6, i64 %alu_9
  store i64 %sel_11, ptr %slot_v2, align 8
  %ld_12 = load i64, ptr %slot_v0, align 8
  %cmp_le_14 = icmp ule i64 16, %ld_12
  %alu_13 = zext i1 %cmp_le_14 to i64
  %ld_15 = load i64, ptr %slot_v0, align 8
  %alu_16 = sub i64 %ld_15, 16
  %ld_17 = load i64, ptr %slot_v0, align 8
  %alu_18 = sub i64 16, %ld_17
  %sel_cond_19 = icmp ne i64 %alu_13, 0
  %sel_20 = select i1 %sel_cond_19, i64 %alu_16, i64 %alu_18
  store i64 %sel_20, ptr %slot_v3, align 8
  %ld_21 = load i64, ptr %slot_v2, align 8
  %ld_22 = load i64, ptr %slot_v2, align 8
  %alu_23 = mul i64 %ld_21, %ld_22
  store i64 %alu_23, ptr %slot_v4, align 8
  %ld_24 = load i64, ptr %slot_v2, align 8
  %ld_25 = load i64, ptr %slot_v3, align 8
  %alu_26 = shl i64 %ld_25, 16
  %alu_27 = or i64 %ld_24, %alu_26
  %ld_28 = load i64, ptr %slot_v0, align 8
  %alu_29 = shl i64 %ld_28, 32
  %alu_30 = or i64 %alu_27, %alu_29
  %ld_31 = load i64, ptr %slot_v4, align 8
  %alu_32 = shl i64 %ld_31, 48
  %alu_33 = or i64 %alu_30, %alu_32
  store i64 %alu_33, ptr %slot_v5, align 8
  %ld_34 = load i64, ptr %slot_v5, align 8
  ret i64 %ld_34
}

; LNIRDecl: lnir_px_luma_acceptance_gate (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_luma_acceptance_gate(i64 noundef %arg_v0, i64 noundef %arg_v1, i64 noundef %arg_v2, i64 noundef %arg_v3) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  store i64 %arg_v2, ptr %slot_v2, align 8
  store i64 %arg_v3, ptr %slot_v3, align 8
  %ld_0 = load i64, ptr %slot_v2, align 8
  %cmp_le_2 = icmp ule i64 6144, %ld_0
  %alu_1 = zext i1 %cmp_le_2 to i64
  %ld_3 = load i64, ptr %slot_v1, align 8
  %ld_4 = load i64, ptr %slot_v0, align 8
  %cmp_le_6 = icmp ule i64 %ld_3, %ld_4
  %alu_5 = zext i1 %cmp_le_6 to i64
  %ld_7 = load i64, ptr %slot_v3, align 8
  %sel_cond_8 = icmp ne i64 %alu_5, 0
  %sel_9 = select i1 %sel_cond_8, i64 0, i64 %ld_7
  %ld_10 = load i64, ptr %slot_v3, align 8
  %sel_cond_11 = icmp ne i64 %alu_1, 0
  %sel_12 = select i1 %sel_cond_11, i64 %sel_9, i64 %ld_10
  store i64 %sel_12, ptr %slot_v4, align 8
  %ld_13 = load i64, ptr %slot_v4, align 8
  ret i64 %ld_13
}

; LNIRDecl: lnir_px_y_studio_clamp_u8 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_y_studio_clamp_u8(i64 noundef %arg_v0) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  %slot_v9 = alloca i64, align 8
  store i64 0, ptr %slot_v9, align 8
  %slot_v10 = alloca i64, align 8
  store i64 0, ptr %slot_v10, align 8
  %slot_v11 = alloca i64, align 8
  store i64 0, ptr %slot_v11, align 8
  %slot_v12 = alloca i64, align 8
  store i64 0, ptr %slot_v12, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %cmp_lt_2 = icmp ult i64 %ld_0, 16
  %alu_1 = zext i1 %cmp_lt_2 to i64
  %ld_3 = load i64, ptr %slot_v0, align 8
  %cmp_lt_5 = icmp ult i64 180, %ld_3
  %alu_4 = zext i1 %cmp_lt_5 to i64
  %ld_6 = load i64, ptr %slot_v0, align 8
  %sel_cond_7 = icmp ne i64 %alu_4, 0
  %sel_8 = select i1 %sel_cond_7, i64 180, i64 %ld_6
  %sel_cond_9 = icmp ne i64 %alu_1, 0
  %sel_10 = select i1 %sel_cond_9, i64 16, i64 %sel_8
  store i64 %sel_10, ptr %slot_v1, align 8
  %ld_11 = load i64, ptr %slot_v1, align 8
  %alu_12 = shl i64 %ld_11, 2
  store i64 %alu_12, ptr %slot_v2, align 8
  %ld_13 = load i64, ptr %slot_v2, align 8
  %cmp_lt_15 = icmp ult i64 %ld_13, 256
  %alu_14 = zext i1 %cmp_lt_15 to i64
  %ld_16 = load i64, ptr %slot_v2, align 8
  %cmp_lt_18 = icmp ult i64 %ld_16, 512
  %alu_17 = zext i1 %cmp_lt_18 to i64
  %sel_cond_19 = icmp ne i64 %alu_17, 0
  %sel_20 = select i1 %sel_cond_19, i64 256, i64 512
  %sel_cond_21 = icmp ne i64 %alu_14, 0
  %sel_22 = select i1 %sel_cond_21, i64 64, i64 %sel_20
  store i64 %sel_22, ptr %slot_v3, align 8
  %ld_23 = load i64, ptr %slot_v2, align 8
  %ld_24 = load i64, ptr %slot_v3, align 8
  %alu_25 = sub i64 %ld_23, %ld_24
  store i64 %alu_25, ptr %slot_v4, align 8
  %ld_26 = load i64, ptr %slot_v4, align 8
  %ld_27 = load i64, ptr %slot_v4, align 8
  %alu_28 = mul i64 %ld_26, %ld_27
  store i64 %alu_28, ptr %slot_v5, align 8
  %ld_29 = load i64, ptr %slot_v5, align 8
  %ld_30 = load i64, ptr %slot_v4, align 8
  %alu_31 = mul i64 %ld_29, %ld_30
  store i64 %alu_31, ptr %slot_v6, align 8
  %ld_32 = load i64, ptr %slot_v4, align 8
  %alu_33 = mul i64 %ld_32, 224833970
  %alu_34 = add i64 1372392461, %alu_33
  %ld_35 = load i64, ptr %slot_v5, align 8
  %alu_36 = mul i64 %ld_35, 145227
  %alu_37 = add i64 %alu_34, %alu_36
  %ld_38 = load i64, ptr %slot_v6, align 8
  %alu_39 = mul i64 %ld_38, 1265
  %alu_40 = add i64 %alu_37, %alu_39
  store i64 %alu_40, ptr %slot_v7, align 8
  %ld_41 = load i64, ptr %slot_v4, align 8
  %alu_42 = mul i64 %ld_41, 386541307
  %alu_43 = add i64 58923248670, %alu_42
  %ld_44 = load i64, ptr %slot_v5, align 8
  %alu_45 = mul i64 %ld_44, 1064769
  %alu_46 = add i64 %alu_43, %alu_45
  %ld_47 = load i64, ptr %slot_v6, align 8
  %alu_48 = mul i64 %ld_47, 2531
  %alu_49 = sub i64 %alu_46, %alu_48
  store i64 %alu_49, ptr %slot_v8, align 8
  %ld_50 = load i64, ptr %slot_v4, align 8
  %alu_51 = mul i64 %ld_50, 440414845
  %alu_52 = add i64 184960219615, %alu_51
  %ld_53 = load i64, ptr %slot_v6, align 8
  %alu_54 = mul i64 %ld_53, 1060
  %alu_55 = add i64 %alu_52, %alu_54
  %ld_56 = load i64, ptr %slot_v5, align 8
  %alu_57 = mul i64 %ld_56, 1173689
  %alu_58 = sub i64 %alu_55, %alu_57
  store i64 %alu_58, ptr %slot_v9, align 8
  %ld_59 = load i64, ptr %slot_v2, align 8
  %cmp_lt_61 = icmp ult i64 %ld_59, 256
  %alu_60 = zext i1 %cmp_lt_61 to i64
  %ld_62 = load i64, ptr %slot_v7, align 8
  %ld_63 = load i64, ptr %slot_v2, align 8
  %cmp_lt_65 = icmp ult i64 %ld_63, 512
  %alu_64 = zext i1 %cmp_lt_65 to i64
  %ld_66 = load i64, ptr %slot_v8, align 8
  %ld_67 = load i64, ptr %slot_v9, align 8
  %sel_cond_68 = icmp ne i64 %alu_64, 0
  %sel_69 = select i1 %sel_cond_68, i64 %ld_66, i64 %ld_67
  %sel_cond_70 = icmp ne i64 %alu_60, 0
  %sel_71 = select i1 %sel_cond_70, i64 %ld_62, i64 %sel_69
  store i64 %sel_71, ptr %slot_v10, align 8
  %ld_72 = load i64, ptr %slot_v10, align 8
  %alu_73 = lshr i64 %ld_72, 30
  store i64 %alu_73, ptr %slot_v11, align 8
  %ld_74 = load i64, ptr %slot_v2, align 8
  %cmp_le_76 = icmp ule i64 %ld_74, 64
  %alu_75 = zext i1 %cmp_le_76 to i64
  %ld_77 = load i64, ptr %slot_v2, align 8
  %cmp_le_79 = icmp ule i64 717, %ld_77
  %alu_78 = zext i1 %cmp_le_79 to i64
  %ld_80 = load i64, ptr %slot_v11, align 8
  %cmp_lt_82 = icmp ult i64 219, %ld_80
  %alu_81 = zext i1 %cmp_lt_82 to i64
  %ld_83 = load i64, ptr %slot_v11, align 8
  %sel_cond_84 = icmp ne i64 %alu_81, 0
  %sel_85 = select i1 %sel_cond_84, i64 219, i64 %ld_83
  %alu_86 = add i64 16, %sel_85
  %sel_cond_87 = icmp ne i64 %alu_78, 0
  %sel_88 = select i1 %sel_cond_87, i64 235, i64 %alu_86
  %sel_cond_89 = icmp ne i64 %alu_75, 0
  %sel_90 = select i1 %sel_cond_89, i64 16, i64 %sel_88
  store i64 %sel_90, ptr %slot_v12, align 8
  %ld_91 = load i64, ptr %slot_v12, align 8
  ret i64 %ld_91
}

; LNIRDecl: lnir_px_bt2020_to_bt709_uv_u8 (assurance=VerifiedKernelProof, isGpuCand=false)
define dso_local i64 @lnir_px_bt2020_to_bt709_uv_u8(i64 noundef %arg_v0, i64 noundef %arg_v1) #0 {
entry:
  %slot_v0 = alloca i64, align 8
  store i64 0, ptr %slot_v0, align 8
  %slot_v1 = alloca i64, align 8
  store i64 0, ptr %slot_v1, align 8
  %slot_v2 = alloca i64, align 8
  store i64 0, ptr %slot_v2, align 8
  %slot_v3 = alloca i64, align 8
  store i64 0, ptr %slot_v3, align 8
  %slot_v4 = alloca i64, align 8
  store i64 0, ptr %slot_v4, align 8
  %slot_v5 = alloca i64, align 8
  store i64 0, ptr %slot_v5, align 8
  %slot_v6 = alloca i64, align 8
  store i64 0, ptr %slot_v6, align 8
  %slot_v7 = alloca i64, align 8
  store i64 0, ptr %slot_v7, align 8
  %slot_v8 = alloca i64, align 8
  store i64 0, ptr %slot_v8, align 8
  store i64 %arg_v0, ptr %slot_v0, align 8
  store i64 %arg_v1, ptr %slot_v1, align 8
  %ld_0 = load i64, ptr %slot_v0, align 8
  %alu_1 = sub i64 %ld_0, 128
  store i64 %alu_1, ptr %slot_v2, align 8
  %ld_2 = load i64, ptr %slot_v1, align 8
  %alu_3 = sub i64 %ld_2, 128
  store i64 %alu_3, ptr %slot_v3, align 8
  %ld_4 = load i64, ptr %slot_v2, align 8
  %alu_5 = mul i64 %ld_4, 2341
  %ld_6 = load i64, ptr %slot_v3, align 8
  %alu_7 = mul i64 %ld_6, 330
  %alu_8 = add i64 %alu_5, %alu_7
  %alu_9 = add i64 %alu_8, 512
  %alu_10 = ashr i64 %alu_9, 10
  %alu_11 = add i64 %alu_10, 128
  store i64 %alu_11, ptr %slot_v4, align 8
  %ld_12 = load i64, ptr %slot_v2, align 8
  %alu_13 = mul i64 %ld_12, 30
  %ld_14 = load i64, ptr %slot_v3, align 8
  %alu_15 = mul i64 %ld_14, 2743
  %alu_16 = add i64 %alu_13, %alu_15
  %alu_17 = add i64 %alu_16, 512
  %alu_18 = ashr i64 %alu_17, 10
  %alu_19 = add i64 %alu_18, 128
  store i64 %alu_19, ptr %slot_v5, align 8
  %ld_20 = load i64, ptr %slot_v4, align 8
  %cmp_le_22 = icmp ule i64 %ld_20, 255
  %alu_21 = zext i1 %cmp_le_22 to i64
  %ld_23 = load i64, ptr %slot_v4, align 8
  %ld_24 = load i64, ptr %slot_v4, align 8
  %alu_25 = lshr i64 %ld_24, 63
  %sel_cond_26 = icmp ne i64 %alu_25, 0
  %sel_27 = select i1 %sel_cond_26, i64 0, i64 255
  %sel_cond_28 = icmp ne i64 %alu_21, 0
  %sel_29 = select i1 %sel_cond_28, i64 %ld_23, i64 %sel_27
  store i64 %sel_29, ptr %slot_v6, align 8
  %ld_30 = load i64, ptr %slot_v5, align 8
  %cmp_le_32 = icmp ule i64 %ld_30, 255
  %alu_31 = zext i1 %cmp_le_32 to i64
  %ld_33 = load i64, ptr %slot_v5, align 8
  %ld_34 = load i64, ptr %slot_v5, align 8
  %alu_35 = lshr i64 %ld_34, 63
  %sel_cond_36 = icmp ne i64 %alu_35, 0
  %sel_37 = select i1 %sel_cond_36, i64 0, i64 255
  %sel_cond_38 = icmp ne i64 %alu_31, 0
  %sel_39 = select i1 %sel_cond_38, i64 %ld_33, i64 %sel_37
  store i64 %sel_39, ptr %slot_v7, align 8
  %ld_40 = load i64, ptr %slot_v7, align 8
  %alu_41 = shl i64 %ld_40, 8
  %ld_42 = load i64, ptr %slot_v6, align 8
  %alu_43 = or i64 %alu_41, %ld_42
  store i64 %alu_43, ptr %slot_v8, align 8
  %ld_44 = load i64, ptr %slot_v8, align 8
  ret i64 %ld_44
}

; Lean 4 C-ABI Wrapper Thunk for swscale_luma_gain_bias_simd
define dso_local ptr @lean_native_abi_swscale_luma_gain_bias_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %ret = call ptr @swscale_luma_gain_bias_simd(ptr %abi_arg0, i64 %unboxed_1, i64 %unboxed_2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for flac_lpc_autocorr_dot_simd
define dso_local ptr @lean_native_abi_flac_lpc_autocorr_dot_simd(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @flac_lpc_autocorr_dot_simd(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for opus_celt_pvq_mix_saxpy_gpu
define dso_local ptr @lean_native_abi_opus_celt_pvq_mix_saxpy_gpu(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @opus_celt_pvq_mix_saxpy_gpu(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for av1_wiener_3tap_sym_gpu
define dso_local ptr @lean_native_abi_av1_wiener_3tap_sym_gpu(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @av1_wiener_3tap_sym_gpu(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for av1_cdef_fma_blend_gpu
define dso_local ptr @lean_native_abi_av1_cdef_fma_blend_gpu(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @av1_cdef_fma_blend_gpu(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for h264_idct_tuple_accum_sroa
define dso_local ptr @lean_native_abi_h264_idct_tuple_accum_sroa(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %ret64 = call i64 @h264_idct_tuple_accum_sroa(i64 %unboxed_0, i64 %unboxed_1)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for bframe_bipred_blend_gpu
define dso_local ptr @lean_native_abi_bframe_bipred_blend_gpu(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @bframe_bipred_blend_gpu(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for hevc_sao_band_offset_add_gpu
define dso_local ptr @lean_native_abi_hevc_sao_band_offset_add_gpu(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @hevc_sao_band_offset_add_gpu(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for aac_imdct_window_mul_gpu
define dso_local ptr @lean_native_abi_aac_imdct_window_mul_gpu(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @aac_imdct_window_mul_gpu(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for prores_qscale_map_simd
define dso_local ptr @lean_native_abi_prores_qscale_map_simd(ptr %abi_arg0) #0 {
entry:
  %ret = call ptr @prores_qscale_map_simd(ptr %abi_arg0)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for boxblur_div9_recip_shift_simd
define dso_local ptr @lean_native_abi_boxblur_div9_recip_shift_simd(ptr %abi_arg0) #0 {
entry:
  %ret = call ptr @boxblur_div9_recip_shift_simd(ptr %abi_arg0)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for pq10_studio_clamp_select_simd
define dso_local ptr @lean_native_abi_pq10_studio_clamp_select_simd(ptr %abi_arg0) #0 {
entry:
  %ret = call ptr @pq10_studio_clamp_select_simd(ptr %abi_arg0)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for swscale_down2x2_box_simd
define dso_local ptr @lean_native_abi_swscale_down2x2_box_simd(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @swscale_down2x2_box_simd(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for swscale_down3x3_box_simd
define dso_local ptr @lean_native_abi_swscale_down3x3_box_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @swscale_down3x3_box_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for swscale_down3to2_bilinear_simd
define dso_local ptr @lean_native_abi_swscale_down3to2_bilinear_simd(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @swscale_down3to2_bilinear_simd(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for av1_cdef_dir_filter_simd
define dso_local ptr @lean_native_abi_av1_cdef_dir_filter_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @av1_cdef_dir_filter_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for extract_u16le_msb8_simd
define dso_local ptr @lean_native_abi_extract_u16le_msb8_simd(ptr %abi_arg0) #0 {
entry:
  %ret = call ptr @extract_u16le_msb8_simd(ptr %abi_arg0)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for luma_stats_moments_simd
define dso_local ptr @lean_native_abi_luma_stats_moments_simd(ptr %abi_arg0) #0 {
entry:
  %ret = call ptr @luma_stats_moments_simd(ptr %abi_arg0)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for luma_stats_pack_simd
define dso_local ptr @lean_native_abi_luma_stats_pack_simd(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @luma_stats_pack_simd(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for luma_acceptance_accum_simd
define dso_local ptr @lean_native_abi_luma_acceptance_accum_simd(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @luma_acceptance_accum_simd(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for luma_acceptance_gate_simd
define dso_local ptr @lean_native_abi_luma_acceptance_gate_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @luma_acceptance_gate_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for bilinear_q8_blend_simd
define dso_local ptr @lean_native_abi_bilinear_q8_blend_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @bilinear_q8_blend_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for bilinear_q8_pack_simd
define dso_local ptr @lean_native_abi_bilinear_q8_pack_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @bilinear_q8_pack_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for bilinear_q8_clamp10_simd
define dso_local ptr @lean_native_abi_bilinear_q8_clamp10_simd(ptr %abi_arg0) #0 {
entry:
  %ret = call ptr @bilinear_q8_clamp10_simd(ptr %abi_arg0)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for av1_cdef_tap_simd
define dso_local ptr @lean_native_abi_av1_cdef_tap_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @av1_cdef_tap_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for down2x2_fused_eq_simd
define dso_local ptr @lean_native_abi_down2x2_fused_eq_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %ret = call ptr @down2x2_fused_eq_simd(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for down2x2_fused_brightness_simd
define dso_local ptr @lean_native_abi_down2x2_fused_brightness_simd(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @down2x2_fused_brightness_simd(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for yuv420p_studio_range_simd
define dso_local ptr @lean_native_abi_yuv420p_studio_range_simd(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @yuv420p_studio_range_simd(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for bt2020_to_bt709_uv_simd
define dso_local ptr @lean_native_abi_bt2020_to_bt709_uv_simd(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %ret = call ptr @bt2020_to_bt709_uv_simd(ptr %abi_arg0, ptr %abi_arg1)
  ret ptr %ret
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_down2x2
define dso_local ptr @lean_native_abi_lnir_px_down2x2(ptr %abi_arg0) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %ret64 = call i64 @lnir_px_down2x2(i64 %unboxed_0)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_down2x2_fused_eq_u8
define dso_local ptr @lean_native_abi_lnir_px_down2x2_fused_eq_u8(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %ret64 = call i64 @lnir_px_down2x2_fused_eq_u8(i64 %unboxed_0, i64 %unboxed_1, i64 %unboxed_2)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_down3x3_u8
define dso_local ptr @lean_native_abi_lnir_px_down3x3_u8(ptr %abi_arg0) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %ret64 = call i64 @lnir_px_down3x3_u8(i64 %unboxed_0)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_down3x3_u16
define dso_local ptr @lean_native_abi_lnir_px_down3x3_u16(ptr %abi_arg0) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %ret64 = call i64 @lnir_px_down3x3_u16(i64 %unboxed_0)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_down3to2_u8
define dso_local ptr @lean_native_abi_lnir_px_down3to2_u8(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2, ptr %abi_arg3, ptr %abi_arg4, ptr %abi_arg5) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %raw_3 = ptrtoint ptr %abi_arg3 to i64
  %unboxed_3 = lshr i64 %raw_3, 1
  %raw_4 = ptrtoint ptr %abi_arg4 to i64
  %unboxed_4 = lshr i64 %raw_4, 1
  %raw_5 = ptrtoint ptr %abi_arg5 to i64
  %unboxed_5 = lshr i64 %raw_5, 1
  %ret64 = call i64 @lnir_px_down3to2_u8(i64 %unboxed_0, i64 %unboxed_1, i64 %unboxed_2, i64 %unboxed_3, i64 %unboxed_4, i64 %unboxed_5)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_down3to2_u16_clamp10
define dso_local ptr @lean_native_abi_lnir_px_down3to2_u16_clamp10(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %ret64 = call i64 @lnir_px_down3to2_u16_clamp10(i64 %unboxed_0, i64 %unboxed_1)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_av1_cdef_tap
define dso_local ptr @lean_native_abi_lnir_px_av1_cdef_tap(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2, ptr %abi_arg3) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %raw_3 = ptrtoint ptr %abi_arg3 to i64
  %unboxed_3 = lshr i64 %raw_3, 1
  %ret64 = call i64 @lnir_px_av1_cdef_tap(i64 %unboxed_0, i64 %unboxed_1, i64 %unboxed_2, i64 %unboxed_3)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_av1_cdef_filter4_u8
define dso_local ptr @lean_native_abi_lnir_px_av1_cdef_filter4_u8(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2, ptr %abi_arg3, ptr %abi_arg4) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %raw_3 = ptrtoint ptr %abi_arg3 to i64
  %unboxed_3 = lshr i64 %raw_3, 1
  %raw_4 = ptrtoint ptr %abi_arg4 to i64
  %unboxed_4 = lshr i64 %raw_4, 1
  %ret64 = call i64 @lnir_px_av1_cdef_filter4_u8(i64 %unboxed_0, i64 %unboxed_1, i64 %unboxed_2, i64 %unboxed_3, i64 %unboxed_4)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_bilinear_q8
define dso_local ptr @lean_native_abi_lnir_px_bilinear_q8(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2, ptr %abi_arg3, ptr %abi_arg4, ptr %abi_arg5) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %raw_3 = ptrtoint ptr %abi_arg3 to i64
  %unboxed_3 = lshr i64 %raw_3, 1
  %raw_4 = ptrtoint ptr %abi_arg4 to i64
  %unboxed_4 = lshr i64 %raw_4, 1
  %raw_5 = ptrtoint ptr %abi_arg5 to i64
  %unboxed_5 = lshr i64 %raw_5, 1
  %ret64 = call i64 @lnir_px_bilinear_q8(i64 %unboxed_0, i64 %unboxed_1, i64 %unboxed_2, i64 %unboxed_3, i64 %unboxed_4, i64 %unboxed_5)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_bilinear_q8_clamp10
define dso_local ptr @lean_native_abi_lnir_px_bilinear_q8_clamp10(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2, ptr %abi_arg3, ptr %abi_arg4, ptr %abi_arg5) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %raw_3 = ptrtoint ptr %abi_arg3 to i64
  %unboxed_3 = lshr i64 %raw_3, 1
  %raw_4 = ptrtoint ptr %abi_arg4 to i64
  %unboxed_4 = lshr i64 %raw_4, 1
  %raw_5 = ptrtoint ptr %abi_arg5 to i64
  %unboxed_5 = lshr i64 %raw_5, 1
  %ret64 = call i64 @lnir_px_bilinear_q8_clamp10(i64 %unboxed_0, i64 %unboxed_1, i64 %unboxed_2, i64 %unboxed_3, i64 %unboxed_4, i64 %unboxed_5)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_extract_u16le_msb8
define dso_local ptr @lean_native_abi_lnir_px_extract_u16le_msb8(ptr %abi_arg0) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %ret64 = call i64 @lnir_px_extract_u16le_msb8(i64 %unboxed_0)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_u16le_to_u10
define dso_local ptr @lean_native_abi_lnir_px_u16le_to_u10(ptr %abi_arg0) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %ret64 = call i64 @lnir_px_u16le_to_u10(i64 %unboxed_0)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_luma_stats_pack
define dso_local ptr @lean_native_abi_lnir_px_luma_stats_pack(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %ret64 = call i64 @lnir_px_luma_stats_pack(i64 %unboxed_0, i64 %unboxed_1, i64 %unboxed_2)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_luma_acceptance_accum
define dso_local ptr @lean_native_abi_lnir_px_luma_acceptance_accum(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %ret64 = call i64 @lnir_px_luma_acceptance_accum(i64 %unboxed_0, i64 %unboxed_1)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_luma_acceptance_gate
define dso_local ptr @lean_native_abi_lnir_px_luma_acceptance_gate(ptr %abi_arg0, ptr %abi_arg1, ptr %abi_arg2, ptr %abi_arg3) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %raw_2 = ptrtoint ptr %abi_arg2 to i64
  %unboxed_2 = lshr i64 %raw_2, 1
  %raw_3 = ptrtoint ptr %abi_arg3 to i64
  %unboxed_3 = lshr i64 %raw_3, 1
  %ret64 = call i64 @lnir_px_luma_acceptance_gate(i64 %unboxed_0, i64 %unboxed_1, i64 %unboxed_2, i64 %unboxed_3)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_y_studio_clamp_u8
define dso_local ptr @lean_native_abi_lnir_px_y_studio_clamp_u8(ptr %abi_arg0) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %ret64 = call i64 @lnir_px_y_studio_clamp_u8(i64 %unboxed_0)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

; Lean 4 C-ABI Wrapper Thunk for lnir_px_bt2020_to_bt709_uv_u8
define dso_local ptr @lean_native_abi_lnir_px_bt2020_to_bt709_uv_u8(ptr %abi_arg0, ptr %abi_arg1) #0 {
entry:
  %raw_0 = ptrtoint ptr %abi_arg0 to i64
  %unboxed_0 = lshr i64 %raw_0, 1
  %raw_1 = ptrtoint ptr %abi_arg1 to i64
  %unboxed_1 = lshr i64 %raw_1, 1
  %ret64 = call i64 @lnir_px_bt2020_to_bt709_uv_u8(i64 %unboxed_0, i64 %unboxed_1)
  %shl = shl i64 %ret64, 1
  %tagged = or i64 %shl, 1
  %boxptr = inttoptr i64 %tagged to ptr
  ret ptr %boxptr
}

attributes #0 = { nounwind uwtable "target-cpu"="apple-m3" "target-features"="+neon,+aes,+sha3" }
attributes #1 = { noinline nounwind optnone uwtable }
attributes #2 = { nocallback nofree nosync nounwind willreturn memory(none) }

!llvm.ident = !{!4}
!0 = distinct !{!0, !1, !7, !8}
!1 = !{!"llvm.loop.vectorize.enable", i1 true}
!2 = !{!"llvm.loop.unroll.count", i32 4}
!3 = distinct !{!3, !5}
!4 = !{!"lean-native LLVM 18 verified backend"}
!5 = !{!"llvm.loop.vectorize.enable", i1 false}
!6 = distinct !{!6, !2}
!7 = !{!"llvm.loop.interleave.count", i32 4}
!8 = !{!"llvm.loop.vectorize.scalable.enable", i1 false}
