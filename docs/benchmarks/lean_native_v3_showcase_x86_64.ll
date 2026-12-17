target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
declare i64 @lean_native_rt_ctor_get_uint64(ptr, i32)
declare void @lean_native_rt_dec(ptr)
declare ptr @lean_native_rt_box(i64)
declare i64 @lean_native_rt_unbox(ptr)
declare ptr @lean_native_rt_alloc_ctor(i32, i32, i32)
declare void @lean_native_rt_ctor_set_uint64(ptr, i32, i64)
declare i32 @lean_native_rt_unbox_uint32(ptr)
declare ptr @lean_native_rt_box_uint32(i32)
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
  %v6_3 = zext i8 %v1_1 to i64
  %t4 = and i64 2, 63
  %t5 = shl i64 %v6_3, %t4
  %t6 = icmp ule i64 %t5, 64
  %v24_7 = zext i1 %t6 to i8
  %t8 = icmp eq i8 %v24_7, 0
  br i1 %t8, label %b0, label %b1
b0:
  %t9 = icmp ule i64 717, %t5
  %v27_10 = zext i1 %t9 to i8
  %t11 = icmp eq i8 %v27_10, 0
  br i1 %t11, label %b2, label %b3
b2:
  %t12 = icmp ult i64 %t5, 256
  %v30_13 = zext i1 %t12 to i8
  %t14 = icmp eq i8 %v30_13, 0
  br i1 %t14, label %b4, label %b5
b4:
  %t15 = icmp ult i64 %t5, 512
  %v33_16 = zext i1 %t15 to i8
  %t17 = icmp eq i8 %v33_16, 0
  br i1 %t17, label %b6, label %b7
b6:
  %v34_18 = sub i64 %t5, 512
  %v35_19 = mul i64 %v34_18, %v34_18
  %v38_20 = mul i64 440414845, %v34_18
  %v39_21 = add i64 184960219615, %v38_20
  %v41_22 = mul i64 %v35_19, %v34_18
  %v42_23 = mul i64 1060, %v41_22
  %v43_24 = add i64 %v39_21, %v42_23
  %v45_25 = mul i64 1173689, %v35_19
  %v46_26 = sub i64 %v43_24, %v45_25
  br label %jp2
b7:
  %t27 = icmp eq i8 %v33_16, 1
  br i1 %t27, label %b8, label %b9
b8:
  %v47_28 = sub i64 %t5, 256
  %v48_29 = mul i64 %v47_28, %v47_28
  %v51_30 = mul i64 386541307, %v47_28
  %v52_31 = add i64 58923248670, %v51_30
  %v54_32 = mul i64 1064769, %v48_29
  %v55_33 = add i64 %v52_31, %v54_32
  %v57_34 = mul i64 %v48_29, %v47_28
  %v58_35 = mul i64 2531, %v57_34
  %v59_36 = sub i64 %v55_33, %v58_35
  br label %jp2
b9:
  unreachable
b5:
  %t37 = icmp eq i8 %v30_13, 1
  br i1 %t37, label %b10, label %b11
b10:
  %v60_38 = sub i64 %t5, 64
  %v61_39 = mul i64 %v60_38, %v60_38
  %v64_40 = mul i64 224833970, %v60_38
  %v65_41 = add i64 1372392461, %v64_40
  %v67_42 = mul i64 145227, %v61_39
  %v68_43 = add i64 %v65_41, %v67_42
  %v70_44 = mul i64 %v61_39, %v60_38
  %v71_45 = mul i64 1265, %v70_44
  %v72_46 = add i64 %v68_43, %v71_45
  br label %jp2
b11:
  unreachable
b3:
  %t47 = icmp eq i8 %v27_10, 1
  br i1 %t47, label %b12, label %b13
b12:
  br label %jp1
b13:
  unreachable
b1:
  %t48 = icmp eq i8 %v24_7, 1
  br i1 %t48, label %b14, label %b15
b14:
  br label %jp1
b15:
  unreachable
jp1:
  %jphi1_9 = phi i64 [ 235, %b12 ], [ 16, %b14 ], [ 235, %b16 ], [ %v21_58, %b18 ]
  %v10_49 = trunc i64 %jphi1_9 to i8
  br label %jp0
jp0:
  %jphi0_2 = phi i8 [ %v10_49, %jp1 ]
  %t51 = zext i8 %jphi0_2 to i64
  %v3_50 = call ptr @lean_native_rt_box(i64 %t51)
  ret ptr %v3_50
jp2:
  %jphi2_13 = phi i64 [ %v46_26, %b6 ], [ %v59_36, %b8 ], [ %v72_46, %b10 ]
  %t52 = and i64 30, 63
  %t53 = lshr i64 %jphi2_13, %t52
  %t54 = icmp ult i64 %t53, 219
  %v18_55 = zext i1 %t54 to i8
  %t56 = icmp eq i8 %v18_55, 0
  br i1 %t56, label %b16, label %b17
b16:
  br label %jp1
b17:
  %t57 = icmp eq i8 %v18_55, 1
  br i1 %t57, label %b18, label %b19
b18:
  %v21_58 = add i64 16, %t53
  br label %jp1
b19:
  unreachable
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
define ccc ptr @l_LeanAV_NativeShowcase_tonemapKneeU64___boxed(ptr %v0_0) {
entry:
  %v1_1 = call i64 @lean_native_rt_ctor_get_uint64(ptr %v0_0, i32 0)
  call void @lean_native_rt_dec(ptr %v0_0)
  %t2 = icmp ule i64 %v1_1, 64
  %v17_3 = zext i1 %t2 to i8
  %t4 = icmp eq i8 %v17_3, 0
  br i1 %t4, label %b0, label %b1
b0:
  %t5 = icmp ule i64 717, %v1_1
  %v20_6 = zext i1 %t5 to i8
  %t7 = icmp eq i8 %v20_6, 0
  br i1 %t7, label %b2, label %b3
b2:
  %t8 = icmp ult i64 %v1_1, 256
  %v23_9 = zext i1 %t8 to i8
  %t10 = icmp eq i8 %v23_9, 0
  br i1 %t10, label %b4, label %b5
b4:
  %t11 = icmp ult i64 %v1_1, 512
  %v26_12 = zext i1 %t11 to i8
  %t13 = icmp eq i8 %v26_12, 0
  br i1 %t13, label %b6, label %b7
b6:
  %v27_14 = sub i64 %v1_1, 512
  %v28_15 = mul i64 %v27_14, %v27_14
  %v31_16 = mul i64 440414845, %v27_14
  %v32_17 = add i64 184960219615, %v31_16
  %v34_18 = mul i64 %v28_15, %v27_14
  %v35_19 = mul i64 1060, %v34_18
  %v36_20 = add i64 %v32_17, %v35_19
  %v38_21 = mul i64 1173689, %v28_15
  %v39_22 = sub i64 %v36_20, %v38_21
  br label %jp1
b7:
  %t23 = icmp eq i8 %v26_12, 1
  br i1 %t23, label %b8, label %b9
b8:
  %v40_24 = sub i64 %v1_1, 256
  %v41_25 = mul i64 %v40_24, %v40_24
  %v44_26 = mul i64 386541307, %v40_24
  %v45_27 = add i64 58923248670, %v44_26
  %v47_28 = mul i64 1064769, %v41_25
  %v48_29 = add i64 %v45_27, %v47_28
  %v50_30 = mul i64 %v41_25, %v40_24
  %v51_31 = mul i64 2531, %v50_30
  %v52_32 = sub i64 %v48_29, %v51_31
  br label %jp1
b9:
  unreachable
b5:
  %t33 = icmp eq i8 %v23_9, 1
  br i1 %t33, label %b10, label %b11
b10:
  %v53_34 = sub i64 %v1_1, 64
  %v54_35 = mul i64 %v53_34, %v53_34
  %v57_36 = mul i64 224833970, %v53_34
  %v58_37 = add i64 1372392461, %v57_36
  %v60_38 = mul i64 145227, %v54_35
  %v61_39 = add i64 %v58_37, %v60_38
  %v63_40 = mul i64 %v54_35, %v53_34
  %v64_41 = mul i64 1265, %v63_40
  %v65_42 = add i64 %v61_39, %v64_41
  br label %jp1
b11:
  unreachable
b3:
  %t43 = icmp eq i8 %v20_6, 1
  br i1 %t43, label %b12, label %b13
b12:
  br label %jp0
b13:
  unreachable
b1:
  %t44 = icmp eq i8 %v17_3, 1
  br i1 %t44, label %b14, label %b15
b14:
  br label %jp0
b15:
  unreachable
jp0:
  %jphi0_2 = phi i64 [ 235, %b12 ], [ 16, %b14 ], [ 235, %b16 ], [ %v14_52, %b18 ]
  %v3_45 = call ptr @lean_native_rt_alloc_ctor(i32 0, i32 0, i32 8)
  call void @lean_native_rt_ctor_set_uint64(ptr %v3_45, i32 0, i64 %jphi0_2)
  ret ptr %v3_45
jp1:
  %jphi1_6 = phi i64 [ %v39_22, %b6 ], [ %v52_32, %b8 ], [ %v65_42, %b10 ]
  %t46 = and i64 30, 63
  %t47 = lshr i64 %jphi1_6, %t46
  %t48 = icmp ult i64 %t47, 219
  %v11_49 = zext i1 %t48 to i8
  %t50 = icmp eq i8 %v11_49, 0
  br i1 %t50, label %b16, label %b17
b16:
  br label %jp0
b17:
  %t51 = icmp eq i8 %v11_49, 1
  br i1 %t51, label %b18, label %b19
b18:
  %v14_52 = add i64 16, %t47
  br label %jp0
b19:
  unreachable
}
define ccc zeroext i8 @l_LeanAV_NativeShowcase_tonemapLumaU8(i8 zeroext %v0_0) {
entry:
  %v1_1 = zext i8 %v0_0 to i64
  %t2 = and i64 2, 63
  %t3 = shl i64 %v1_1, %t2
  %t4 = icmp ule i64 %t3, 64
  %v19_5 = zext i1 %t4 to i8
  %t6 = icmp eq i8 %v19_5, 0
  br i1 %t6, label %b0, label %b1
b0:
  %t7 = icmp ule i64 717, %t3
  %v22_8 = zext i1 %t7 to i8
  %t9 = icmp eq i8 %v22_8, 0
  br i1 %t9, label %b2, label %b3
b2:
  %t10 = icmp ult i64 %t3, 256
  %v25_11 = zext i1 %t10 to i8
  %t12 = icmp eq i8 %v25_11, 0
  br i1 %t12, label %b4, label %b5
b4:
  %t13 = icmp ult i64 %t3, 512
  %v28_14 = zext i1 %t13 to i8
  %t15 = icmp eq i8 %v28_14, 0
  br i1 %t15, label %b6, label %b7
b6:
  %v29_16 = sub i64 %t3, 512
  %v30_17 = mul i64 %v29_16, %v29_16
  %v33_18 = mul i64 440414845, %v29_16
  %v34_19 = add i64 184960219615, %v33_18
  %v36_20 = mul i64 %v30_17, %v29_16
  %v37_21 = mul i64 1060, %v36_20
  %v38_22 = add i64 %v34_19, %v37_21
  %v40_23 = mul i64 1173689, %v30_17
  %v41_24 = sub i64 %v38_22, %v40_23
  br label %jp1
b7:
  %t25 = icmp eq i8 %v28_14, 1
  br i1 %t25, label %b8, label %b9
b8:
  %v42_26 = sub i64 %t3, 256
  %v43_27 = mul i64 %v42_26, %v42_26
  %v46_28 = mul i64 386541307, %v42_26
  %v47_29 = add i64 58923248670, %v46_28
  %v49_30 = mul i64 1064769, %v43_27
  %v50_31 = add i64 %v47_29, %v49_30
  %v52_32 = mul i64 %v43_27, %v42_26
  %v53_33 = mul i64 2531, %v52_32
  %v54_34 = sub i64 %v50_31, %v53_33
  br label %jp1
b9:
  unreachable
b5:
  %t35 = icmp eq i8 %v25_11, 1
  br i1 %t35, label %b10, label %b11
b10:
  %v55_36 = sub i64 %t3, 64
  %v56_37 = mul i64 %v55_36, %v55_36
  %v59_38 = mul i64 224833970, %v55_36
  %v60_39 = add i64 1372392461, %v59_38
  %v62_40 = mul i64 145227, %v56_37
  %v63_41 = add i64 %v60_39, %v62_40
  %v65_42 = mul i64 %v56_37, %v55_36
  %v66_43 = mul i64 1265, %v65_42
  %v67_44 = add i64 %v63_41, %v66_43
  br label %jp1
b11:
  unreachable
b3:
  %t45 = icmp eq i8 %v22_8, 1
  br i1 %t45, label %b12, label %b13
b12:
  br label %jp0
b13:
  unreachable
b1:
  %t46 = icmp eq i8 %v19_5, 1
  br i1 %t46, label %b14, label %b15
b14:
  br label %jp0
b15:
  unreachable
jp0:
  %jphi0_4 = phi i64 [ 235, %b12 ], [ 16, %b14 ], [ 235, %b16 ], [ %v16_54, %b18 ]
  %v5_47 = trunc i64 %jphi0_4 to i8
  ret i8 %v5_47
jp1:
  %jphi1_8 = phi i64 [ %v41_24, %b6 ], [ %v54_34, %b8 ], [ %v67_44, %b10 ]
  %t48 = and i64 30, 63
  %t49 = lshr i64 %jphi1_8, %t48
  %t50 = icmp ult i64 %t49, 219
  %v13_51 = zext i1 %t50 to i8
  %t52 = icmp eq i8 %v13_51, 0
  br i1 %t52, label %b16, label %b17
b16:
  br label %jp0
b17:
  %t53 = icmp eq i8 %v13_51, 1
  br i1 %t53, label %b18, label %b19
b18:
  %v16_54 = add i64 16, %t49
  br label %jp0
b19:
  unreachable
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
define ccc i64 @l_LeanAV_NativeShowcase_tonemapKneeU64(i64 %v0_0) {
entry:
  %t1 = icmp ule i64 %v0_0, 64
  %v12_2 = zext i1 %t1 to i8
  %t3 = icmp eq i8 %v12_2, 0
  br i1 %t3, label %b0, label %b1
b0:
  %t4 = icmp ule i64 717, %v0_0
  %v15_5 = zext i1 %t4 to i8
  %t6 = icmp eq i8 %v15_5, 0
  br i1 %t6, label %b2, label %b3
b2:
  %t7 = icmp ult i64 %v0_0, 256
  %v18_8 = zext i1 %t7 to i8
  %t9 = icmp eq i8 %v18_8, 0
  br i1 %t9, label %b4, label %b5
b4:
  %t10 = icmp ult i64 %v0_0, 512
  %v21_11 = zext i1 %t10 to i8
  %t12 = icmp eq i8 %v21_11, 0
  br i1 %t12, label %b6, label %b7
b6:
  %v22_13 = sub i64 %v0_0, 512
  %v23_14 = mul i64 %v22_13, %v22_13
  %v26_15 = mul i64 440414845, %v22_13
  %v27_16 = add i64 184960219615, %v26_15
  %v29_17 = mul i64 %v23_14, %v22_13
  %v30_18 = mul i64 1060, %v29_17
  %v31_19 = add i64 %v27_16, %v30_18
  %v33_20 = mul i64 1173689, %v23_14
  %v34_21 = sub i64 %v31_19, %v33_20
  br label %jp0
b7:
  %t22 = icmp eq i8 %v21_11, 1
  br i1 %t22, label %b8, label %b9
b8:
  %v35_23 = sub i64 %v0_0, 256
  %v36_24 = mul i64 %v35_23, %v35_23
  %v39_25 = mul i64 386541307, %v35_23
  %v40_26 = add i64 58923248670, %v39_25
  %v42_27 = mul i64 1064769, %v36_24
  %v43_28 = add i64 %v40_26, %v42_27
  %v45_29 = mul i64 %v36_24, %v35_23
  %v46_30 = mul i64 2531, %v45_29
  %v47_31 = sub i64 %v43_28, %v46_30
  br label %jp0
b9:
  unreachable
b5:
  %t32 = icmp eq i8 %v18_8, 1
  br i1 %t32, label %b10, label %b11
b10:
  %v48_33 = sub i64 %v0_0, 64
  %v49_34 = mul i64 %v48_33, %v48_33
  %v52_35 = mul i64 224833970, %v48_33
  %v53_36 = add i64 1372392461, %v52_35
  %v55_37 = mul i64 145227, %v49_34
  %v56_38 = add i64 %v53_36, %v55_37
  %v58_39 = mul i64 %v49_34, %v48_33
  %v59_40 = mul i64 1265, %v58_39
  %v60_41 = add i64 %v56_38, %v59_40
  br label %jp0
b11:
  unreachable
b3:
  %t42 = icmp eq i8 %v15_5, 1
  br i1 %t42, label %b12, label %b13
b12:
  ret i64 235
b13:
  unreachable
b1:
  %t43 = icmp eq i8 %v12_2, 1
  br i1 %t43, label %b14, label %b15
b14:
  ret i64 16
b15:
  unreachable
jp0:
  %jphi0_1 = phi i64 [ %v34_21, %b6 ], [ %v47_31, %b8 ], [ %v60_41, %b10 ]
  %t44 = and i64 30, 63
  %t45 = lshr i64 %jphi0_1, %t44
  %t46 = icmp ult i64 %t45, 219
  %v6_47 = zext i1 %t46 to i8
  %t48 = icmp eq i8 %v6_47, 0
  br i1 %t48, label %b16, label %b17
b16:
  ret i64 235
b17:
  %t49 = icmp eq i8 %v6_47, 1
  br i1 %t49, label %b18, label %b19
b18:
  %v9_50 = add i64 16, %t45
  ret i64 %v9_50
b19:
  unreachable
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