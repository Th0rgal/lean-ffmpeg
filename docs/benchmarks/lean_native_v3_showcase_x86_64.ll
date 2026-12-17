target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
declare i32 @lean_native_rt_unbox_uint32(ptr)
declare void @lean_native_rt_dec(ptr)
declare ptr @lean_native_rt_box_uint32(i32)
declare i64 @lean_native_rt_ctor_get_uint64(ptr, i32)
declare ptr @lean_native_rt_box(i64)
declare i64 @lean_native_rt_unbox(ptr)
declare i32 @lean_native_rt_uint8_to_uint32(i8 zeroext)
define ccc ptr @l_LeanAV_NativeShowcase_tonemapKneeU32___boxed(ptr %v0_0) {
entry:
  %v1_1 = call i32 @lean_native_rt_unbox_uint32(ptr %v0_0)
  call void @lean_native_rt_dec(ptr %v0_0)
  %t2 = icmp ule i32 %v1_1, 64
  %v8_3 = zext i1 %t2 to i8
  %t4 = icmp eq i8 %v8_3, 0
  br i1 %t4, label %b0, label %b1
b0:
  %t5 = icmp ule i32 940, %v1_1
  %v11_6 = zext i1 %t5 to i8
  %t7 = icmp eq i8 %v11_6, 0
  br i1 %t7, label %b2, label %b3
b2:
  %v12_8 = sub i32 %v1_1, 64
  %v15_9 = mul i32 %v12_8, 219
  %v16_10 = add i32 105120, %v15_9
  %v17_11 = mul i32 %v12_8, %v16_10
  %v20_12 = mul i32 %v12_8, 876
  %v21_13 = add i32 420480, %v20_12
  %t14 = icmp eq i32 %v21_13, 0
  %t15 = select i1 %t14, i32 1, i32 %v21_13
  %t16 = udiv i32 %v17_11, %t15
  %t17 = select i1 %t14, i32 0, i32 %t16
  %t18 = icmp ult i32 %t17, 219
  %v24_19 = zext i1 %t18 to i8
  %t20 = icmp eq i8 %v24_19, 0
  br i1 %t20, label %b4, label %b5
b4:
  br label %jp0
b5:
  %t21 = icmp eq i8 %v24_19, 1
  br i1 %t21, label %b6, label %b7
b6:
  %v27_22 = add i32 16, %t17
  br label %jp0
b7:
  unreachable
b3:
  %t23 = icmp eq i8 %v11_6, 1
  br i1 %t23, label %b8, label %b9
b8:
  br label %jp0
b9:
  unreachable
b1:
  %t24 = icmp eq i8 %v8_3, 1
  br i1 %t24, label %b10, label %b11
b10:
  br label %jp0
b11:
  unreachable
jp0:
  %jphi0_2 = phi i32 [ 235, %b4 ], [ %v27_22, %b6 ], [ 235, %b8 ], [ 16, %b10 ]
  %v3_25 = call ptr @lean_native_rt_box_uint32(i32 %jphi0_2)
  ret ptr %v3_25
}
define ccc ptr @l_LeanAV_NativeShowcase_annexBStartCode3U64___boxed(ptr %v0_0) {
entry:
  %v1_1 = call i64 @lean_native_rt_ctor_get_uint64(ptr %v0_0, i32 0)
  call void @lean_native_rt_dec(ptr %v0_0)
  %v7_2 = and i64 %v1_1, 16777215
  %t3 = icmp eq i64 %v7_2, 65536
  %v10_4 = zext i1 %t3 to i8
  %t6 = zext i8 %v10_4 to i64
  %v3_5 = call ptr @lean_native_rt_box(i64 %t6)
  ret ptr %v3_5
}
define ccc ptr @l_LeanAV_NativeShowcase_tonemapLumaU8___boxed(ptr %v0_0) {
entry:
  %t2 = call i64 @lean_native_rt_unbox(ptr %v0_0)
  %v1_1 = trunc i64 %t2 to i8
  %v6_3 = call i32 @lean_native_rt_uint8_to_uint32(i8 %v1_1)
  %t4 = and i32 2, 31
  %t5 = shl i32 %v6_3, %t4
  %t6 = icmp ule i32 %t5, 64
  %v15_7 = zext i1 %t6 to i8
  %t8 = icmp eq i8 %v15_7, 0
  br i1 %t8, label %b0, label %b1
b0:
  %t9 = icmp ule i32 940, %t5
  %v18_10 = zext i1 %t9 to i8
  %t11 = icmp eq i8 %v18_10, 0
  br i1 %t11, label %b2, label %b3
b2:
  %v19_12 = sub i32 %t5, 64
  %v22_13 = mul i32 %v19_12, 219
  %v23_14 = add i32 105120, %v22_13
  %v24_15 = mul i32 %v19_12, %v23_14
  %v27_16 = mul i32 %v19_12, 876
  %v28_17 = add i32 420480, %v27_16
  %t18 = icmp eq i32 %v28_17, 0
  %t19 = select i1 %t18, i32 1, i32 %v28_17
  %t20 = udiv i32 %v24_15, %t19
  %t21 = select i1 %t18, i32 0, i32 %t20
  %t22 = icmp ult i32 %t21, 219
  %v31_23 = zext i1 %t22 to i8
  %t24 = icmp eq i8 %v31_23, 0
  br i1 %t24, label %b4, label %b5
b4:
  br label %jp1
b5:
  %t25 = icmp eq i8 %v31_23, 1
  br i1 %t25, label %b6, label %b7
b6:
  %v34_26 = add i32 16, %t21
  br label %jp1
b7:
  unreachable
b3:
  %t27 = icmp eq i8 %v18_10, 1
  br i1 %t27, label %b8, label %b9
b8:
  br label %jp1
b9:
  unreachable
b1:
  %t28 = icmp eq i8 %v15_7, 1
  br i1 %t28, label %b10, label %b11
b10:
  br label %jp1
b11:
  unreachable
jp1:
  %jphi1_9 = phi i32 [ 235, %b4 ], [ %v34_26, %b6 ], [ 235, %b8 ], [ 16, %b10 ]
  %v10_29 = trunc i32 %jphi1_9 to i8
  br label %jp0
jp0:
  %jphi0_2 = phi i8 [ %v10_29, %jp1 ]
  %t31 = zext i8 %jphi0_2 to i64
  %v3_30 = call ptr @lean_native_rt_box(i64 %t31)
  ret ptr %v3_30
}
define ccc ptr @l_LeanAV_NativeShowcase_hasZeroByteU64___boxed(ptr %v0_0) {
entry:
  %v1_1 = call i64 @lean_native_rt_ctor_get_uint64(ptr %v0_0, i32 0)
  call void @lean_native_rt_dec(ptr %v0_0)
  %v7_2 = sub i64 %v1_1, 72340172838076673
  %v8_3 = xor i64 %v1_1, 18446744073709551615
  %v9_4 = and i64 %v7_2, %v8_3
  %v11_5 = and i64 %v9_4, 9259542123273814144
  %t6 = icmp eq i64 %v11_5, 0
  %v14_7 = zext i1 %t6 to i8
  %t8 = icmp eq i8 %v14_7, 0
  br i1 %t8, label %b0, label %b1
b0:
  br label %jp0
b1:
  %t9 = icmp eq i8 %v14_7, 1
  br i1 %t9, label %b2, label %b3
b2:
  br label %jp0
b3:
  unreachable
jp0:
  %jphi0_2 = phi i8 [ 1, %b0 ], [ 0, %b2 ]
  %t11 = zext i8 %jphi0_2 to i64
  %v3_10 = call ptr @lean_native_rt_box(i64 %t11)
  ret ptr %v3_10
}
define ccc zeroext i8 @l_LeanAV_NativeShowcase_tonemapLumaU8(i8 zeroext %v0_0) {
entry:
  %v1_1 = call i32 @lean_native_rt_uint8_to_uint32(i8 %v0_0)
  %t2 = and i32 2, 31
  %t3 = shl i32 %v1_1, %t2
  %t4 = icmp ule i32 %t3, 64
  %v10_5 = zext i1 %t4 to i8
  %t6 = icmp eq i8 %v10_5, 0
  br i1 %t6, label %b0, label %b1
b0:
  %t7 = icmp ule i32 940, %t3
  %v13_8 = zext i1 %t7 to i8
  %t9 = icmp eq i8 %v13_8, 0
  br i1 %t9, label %b2, label %b3
b2:
  %v14_10 = sub i32 %t3, 64
  %v17_11 = mul i32 %v14_10, 219
  %v18_12 = add i32 105120, %v17_11
  %v19_13 = mul i32 %v14_10, %v18_12
  %v22_14 = mul i32 %v14_10, 876
  %v23_15 = add i32 420480, %v22_14
  %t16 = icmp eq i32 %v23_15, 0
  %t17 = select i1 %t16, i32 1, i32 %v23_15
  %t18 = udiv i32 %v19_13, %t17
  %t19 = select i1 %t16, i32 0, i32 %t18
  %t20 = icmp ult i32 %t19, 219
  %v26_21 = zext i1 %t20 to i8
  %t22 = icmp eq i8 %v26_21, 0
  br i1 %t22, label %b4, label %b5
b4:
  br label %jp0
b5:
  %t23 = icmp eq i8 %v26_21, 1
  br i1 %t23, label %b6, label %b7
b6:
  %v29_24 = add i32 16, %t19
  br label %jp0
b7:
  unreachable
b3:
  %t25 = icmp eq i8 %v13_8, 1
  br i1 %t25, label %b8, label %b9
b8:
  br label %jp0
b9:
  unreachable
b1:
  %t26 = icmp eq i8 %v10_5, 1
  br i1 %t26, label %b10, label %b11
b10:
  br label %jp0
b11:
  unreachable
jp0:
  %jphi0_4 = phi i32 [ 235, %b4 ], [ %v29_24, %b6 ], [ 235, %b8 ], [ 16, %b10 ]
  %v5_27 = trunc i32 %jphi0_4 to i8
  ret i8 %v5_27
}
define ccc zeroext i8 @l_LeanAV_NativeShowcase_hasZeroByteU64(i64 %v0_0) {
entry:
  %v2_1 = sub i64 %v0_0, 72340172838076673
  %v3_2 = xor i64 %v0_0, 18446744073709551615
  %v4_3 = and i64 %v2_1, %v3_2
  %v6_4 = and i64 %v4_3, 9259542123273814144
  %t5 = icmp eq i64 %v6_4, 0
  %v9_6 = zext i1 %t5 to i8
  %t7 = icmp eq i8 %v9_6, 0
  br i1 %t7, label %b0, label %b1
b0:
  ret i8 1
b1:
  %t8 = icmp eq i8 %v9_6, 1
  br i1 %t8, label %b2, label %b3
b2:
  ret i8 0
b3:
  unreachable
}
define ccc i32 @l_LeanAV_NativeShowcase_tonemapKneeU32(i32 %v0_0) {
entry:
  %t1 = icmp ule i32 %v0_0, 64
  %v3_2 = zext i1 %t1 to i8
  %t3 = icmp eq i8 %v3_2, 0
  br i1 %t3, label %b0, label %b1
b0:
  %t4 = icmp ule i32 940, %v0_0
  %v6_5 = zext i1 %t4 to i8
  %t6 = icmp eq i8 %v6_5, 0
  br i1 %t6, label %b2, label %b3
b2:
  %v7_7 = sub i32 %v0_0, 64
  %v10_8 = mul i32 %v7_7, 219
  %v11_9 = add i32 105120, %v10_8
  %v12_10 = mul i32 %v7_7, %v11_9
  %v15_11 = mul i32 %v7_7, 876
  %v16_12 = add i32 420480, %v15_11
  %t13 = icmp eq i32 %v16_12, 0
  %t14 = select i1 %t13, i32 1, i32 %v16_12
  %t15 = udiv i32 %v12_10, %t14
  %t16 = select i1 %t13, i32 0, i32 %t15
  %t17 = icmp ult i32 %t16, 219
  %v19_18 = zext i1 %t17 to i8
  %t19 = icmp eq i8 %v19_18, 0
  br i1 %t19, label %b4, label %b5
b4:
  ret i32 235
b5:
  %t20 = icmp eq i8 %v19_18, 1
  br i1 %t20, label %b6, label %b7
b6:
  %v22_21 = add i32 16, %t16
  ret i32 %v22_21
b7:
  unreachable
b3:
  %t22 = icmp eq i8 %v6_5, 1
  br i1 %t22, label %b8, label %b9
b8:
  ret i32 235
b9:
  unreachable
b1:
  %t23 = icmp eq i8 %v3_2, 1
  br i1 %t23, label %b10, label %b11
b10:
  ret i32 16
b11:
  unreachable
}
define ccc ptr @l_LeanAV_NativeShowcase_box3x3RecipU32___boxed(ptr %v0_0) {
entry:
  %v1_1 = call i32 @lean_native_rt_unbox_uint32(ptr %v0_0)
  call void @lean_native_rt_dec(ptr %v0_0)
  %v7_2 = add i32 %v1_1, 4
  %v9_3 = mul i32 %v7_2, 7282
  %t4 = and i32 16, 31
  %t5 = lshr i32 %v9_3, %t4
  %v3_6 = call ptr @lean_native_rt_box_uint32(i32 %t5)
  ret ptr %v3_6
}
define ccc i32 @l_LeanAV_NativeShowcase_box3x3RecipU32(i32 %v0_0) {
entry:
  %v2_1 = add i32 %v0_0, 4
  %v4_2 = mul i32 %v2_1, 7282
  %t3 = and i32 16, 31
  %t4 = lshr i32 %v4_2, %t3
  ret i32 %t4
}
define ccc zeroext i8 @l_LeanAV_NativeShowcase_annexBStartCode3U64(i64 %v0_0) {
entry:
  %v2_1 = and i64 %v0_0, 16777215
  %t2 = icmp eq i64 %v2_1, 65536
  %v5_3 = zext i1 %t2 to i8
  ret i8 %v5_3
}