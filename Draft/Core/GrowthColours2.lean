module

public import Draft.Core.GrowthColours

@[expose] public section

/-! The explicit extra six-vertex colourings in group 3. -/

namespace Seven.Bounded.GrowthSupport

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Row := ⟨49,3,0,false,false,13,[0x4281494,0x3b9429a,0x2f1630,0x55a1609,0x54ca80a,0x676140f,0x5c1c2ed,0x2704302,0x6061520,0x676140c,0x55a1624,0x1702c60,0x6061491,0x4281498,0x2c442b6,0x4a816df,0x270433a,0x311434f,0x4281752,0x4281555,0x3994214,0x311424c,0x2c4428b,0x4a814de,0x508a8ea,0x2844309,0x5061721]⟩
private theorem c0 : r0.checked=true := by decide +kernel
private def r1 : Row := ⟨49,3,0,false,true,23,[]⟩
private theorem c1 : r1.checked=true := by decide +kernel
private def r2 : Row := ⟨49,3,0,true,false,19,[0x676146f,0x662a88d,0x6361430,0x2704242,0x3114248,0x3b9420a,0x3b9429c,0x3b9420c,0x5cca80f,0x54ca824,0x3994233,0x3994234,0x1502837,0x3b94250,0x5cca6d6,0x5c1c2e2,0x5c1c2e5,0x4f16eb,0x508a74d,0x6761414,0x394ac16,0x9aa646,0x2701a5b,0x2c44314,0x4c41517,0x6061523,0x551c328,0x2704339]⟩
private theorem c2 : r2.checked=true := by decide +kernel
private def r3 : Row := ⟨49,3,0,true,true,21,[0x394d52c,0x3996234]⟩
private theorem c3 : r3.checked=true := by decide +kernel
private def r4 : Row := ⟨50,1,0,false,false,18,[0x4384350,0x28c1a46]⟩
private theorem c4 : r4.checked=true := by decide +kernel
private def r5 : Row := ⟨50,1,0,false,true,19,[0x3a5666f,0x266e68d,0x32e230,0x5ca6642,0x380d448,0x542620a,0x3b0ba9c,0x45d40c,0x381620f,0x5426224,0x380d433,0x540d434,0x380d437,0x4a5d450,0x5d0bad6,0x42162e2,0x62162e5,0x14262eb,0x518b14d,0x3816214,0x3816216,0x280d446,0x16a665b,0x4d53114,0x39d117,0x518b123,0x439d128,0x278b139]⟩
private theorem c5 : r5.checked=true := by decide +kernel
private def r6 : Row := ⟨50,1,0,true,false,0,[0x1ac283e,0x28c2846,0x2784271,0x2d414e5,0x438431f,0x1541549]⟩
private theorem c6 : r6.checked=true := by decide +kernel
private def r7 : Row := ⟨50,1,0,true,true,5,[0x3a56608,0x4a5d49c,0x266e720,0x1b33b3f,0x4a5660a,0x665660c,0x266e62b,0x318b048,0x16a6630,0x518b07b,0x318b08d,0x4d530d5,0x4a5d52f,0x5ca6626,0x318b092,0x38162a3,0x32e2b5,0x2d2e312,0x421631f,0x4216321]⟩
private theorem c7 : r7.checked=true := by decide +kernel
private def r8 : Row := ⟨52,3,0,false,false,7,[0x4581432,0x3c142eb]⟩
private theorem c8 : r8.checked=true := by decide +kernel
private def r9 : Row := ⟨52,3,0,false,true,23,[]⟩
private theorem c9 : r9.checked=true := by decide +kernel
private def r10 : Row := ⟨52,3,0,true,false,19,[0x474146f,0x560a88d,0x4741430,0x3c14242,0x2b84248,0x2b8420a,0x2b8429c,0x2b8420c,0x1cc280f,0x1cc2824,0x599c233,0x599c234,0x4581437,0x2b84250,0x56216d6,0x22c42e2,0x22c42e5,0x44c14eb,0x353154d,0x4741414,0x1942816,0x598a646,0x562165b,0x22c4314,0x1cc2917,0x52e1723,0x2344328,0x4741739]⟩
private theorem c10 : r10.checked=true := by decide +kernel
private def r11 : Row := ⟨52,3,0,true,true,13,[0x459d094,0x2b8ba9a,0x773a30,0x2b8b009,0x358d40a,0x475300f,0x3c0d4ed,0x350d502,0x210b120,0x475660c,0x459d024,0x5626260,0x3356291,0x52a6298,0x40566b6,0x409d4df,0x570b93a,0x350d54f,0x210b152,0x3356355,0x598b814,0x6a2544c,0x3c0d48b,0x6a138de,0x3c162ea,0x570b909,0x210b121]⟩
private theorem c11 : r11.checked=true := by decide +kernel
private def r12 : Row := ⟨55,0,1,false,false,2,[0x4445438,0x23062e5]⟩
private theorem c12 : r12.checked=true := by decide +kernel
private def r13 : Row := ⟨55,0,1,false,true,12,[0x2306294,0x468629a,0x1166230,0x1c84317,0x10f4323,0x4686209,0x468620a,0x2b0620c,0x2b06216,0x20cd424,0x116025a,0x2306298,0x1c862b6,0xaf02e5,0x20c84f3,0x3434333,0x4684337,0x188433a,0x1c8434f,0x468622c,0x2b06247,0x53a025e,0xaf026f,0x116028b,0x53a028d,0xaf02de,0x58cd535,0x2305555]⟩
private theorem c13 : r13.checked=true := by decide +kernel
private def r14 : Row := ⟨55,0,1,true,false,0,[0x354a63e,0x214a646,0x568e671,0x6b116e5,0x214a71f,0x4191749]⟩
private theorem c14 : r14.checked=true := by decide +kernel
private def r15 : Row := ⟨55,0,1,true,true,6,[0x568e608,0x642cc58,0x5819a78,0x214a6f3,0x354e60d,0x588e616,0x3c8e624,0x354a72f,0x3316630,0x6b16648,0x3d116a3,0x214e61a,0x588e634,0x2acca38,0x214e654,0x5219a65,0x331167f,0x3d1168b,0x3311692,0x214a6c2,0x6a63adb,0x3232752]⟩
private theorem c15 : r15.checked=true := by decide +kernel
private def r16 : Row := ⟨59,2,1,false,false,21,[0x155832c,0x422a834]⟩
private theorem c16 : r16.checked=true := by decide +kernel
private def r17 : Row := ⟨59,2,1,false,true,23,[]⟩
private theorem c17 : r17.checked=true := by decide +kernel
private def r18 : Row := ⟨59,2,1,true,false,12,[0x5434a94,0x28f509a,0x3829430,0x155e117,0x17a8523,0x621a809,0x422a80a,0x621a80c,0x5434216,0x5434224,0x382a65a,0x621cc98,0x15582b6,0x631d0e5,0x28194f3,0x38ab133,0x43ab137,0x38ab13a,0x155834f,0x382942c,0x2d1d447,0x422a85e,0x38ab06f,0x141c28b,0x31aba8d,0x28194de,0x38ab135,0x2d58555]⟩
private theorem c18 : r18.checked=true := by decide +kernel
private def r19 : Row := ⟨59,2,1,true,true,13,[0x2819694,0x155e09a,0x31aba30,0x38ab009,0x43ab00a,0x38ab00f,0x15582ed,0x38ab102,0x2819520,0x631d00c,0x38ae624,0x2d58460,0x2d58491,0x2819698,0x1b1e2b6,0x15582df,0x141c33a,0x141c34f,0x621a952,0x2d1d555,0x38ab014,0x155824c,0x155828b,0x2d584de,0x4af02ea,0x38ab109,0x3829521]⟩
private theorem c19 : r19.checked=true := by decide +kernel
private def r20 : Row := ⟨62,2,1,false,false,13,[0x56b4294,0x18e849a,0x1199630,0x3d29409,0x417260a,0x219960f,0x346d0ed,0x18e8502,0x332e120,0x219960c,0x3d29424,0x645b060,0x645b091,0x2398898,0x446d0b6,0x346d0df,0x119973a,0x189b14f,0x645b152,0x645b155,0x1199614,0x189b04c,0x189b08b,0x645d0de,0x446d0ea,0x189e709,0x689e121]⟩
private theorem c20 : r20.checked=true := by decide +kernel
private def r21 : Row := ⟨62,2,1,false,true,23,[]⟩
private theorem c21 : r21.checked=true := by decide +kernel
private def r22 : Row := ⟨62,2,1,true,false,12,[0x56b4c94,0x446d09a,0x1d29430,0x189e117,0x18e8523,0x6a5a809,0x466ac0a,0x2a5a80c,0x56b4216,0x56b4224,0x1c9b85a,0x2335c98,0x45702b6,0x645d0e5,0x2199af3,0x189b133,0x446b137,0x189b13a,0x119974f,0x3d2942c,0x3d2d447,0x466d45e,0x189b06f,0x189e68b,0x2a5b88d,0x2b362de,0x239b135,0x2398955]⟩
private theorem c22 : r22.checked=true := by decide +kernel
private def r23 : Row := ⟨62,2,1,true,true,7,[0x58b6632,0x6a5a6eb]⟩
private theorem c23 : r23.checked=true := by decide +kernel
private def r24 : Row := ⟨65,0,1,false,false,23,[]⟩
private theorem c24 : r24.checked=true := by decide +kernel
private def r25 : Row := ⟨65,0,1,false,true,19,[0x311026f,0x551828d,0x15a5430,0x5118242,0x62a8248,0x4cd620a,0x4cd629c,0x2c2e20c,0x3a3540f,0x262e224,0x6710233,0x4b94234,0x3b94237,0x5118250,0x61102d6,0x31102e2,0x61102e5,0x67102eb,0x163554d,0x1ba5414,0x5c1e216,0x435c246,0x4b9425b,0x5ac314,0x5ac317,0x14f1523,0x3b94328,0x35c339]⟩
private theorem c25 : r25.checked=true := by decide +kernel
private def r26 : Row := ⟨65,0,1,true,false,16,[0x2702636,0x3113a40,0x1ba2645,0x1702654,0x3a33a5d,0x1a85cc1,0x2703b27,0x4cd1b2d,0x60a9732,0x1761748,0x2703b4a,0x6713a33,0x1ba263f,0x5066673,0x5066682,0x274ccb4,0x9aa702,0x55a2720,0x1a81754,0x2702632,0x29aa638,0x4285c48,0x2702652,0x4c4666c,0x4c46679,0x5066681,0x3074ab5,0x1a816ca,0x676172b,0x60a972f,0x4cd1b30,0x3113b35,0x636173f,0x4281749]⟩
private theorem c26 : r26.checked=true := by decide +kernel
private def r27 : Row := ⟨65,0,1,true,true,19,[0x308dc6f,0x3a8dc8d,0x1503a30,0x5066642,0x4c46648,0x4c4660a,0x60a969c,0x284660c,0x506660f,0x2846624,0x4c46633,0x4c46634,0x3b94a37,0x5066650,0x1ba26d6,0x3113ae2,0x27026e5,0x17026eb,0x170274d,0x3113a14,0x2c46616,0x2c46646,0x284665b,0x4f1b14,0x1761717,0x1a81723,0x4c44b28,0x35cd39]⟩
private theorem c27 : r27.checked=true := by decide +kernel
private def r28 : Row := ⟨65,2,3,false,false,9,[0x5c63016,0x5c63029,0x3a8e02f,0x508b841,0x5ccb092,0x62d552e]⟩
private theorem c28 : r28.checked=true := by decide +kernel
private def r29 : Row := ⟨65,2,3,false,true,12,[0x2948294,0x611549a,0x6715030,0x508c317,0x4b93123,0x3089409,0x308940a,0x308940c,0x3a8e016,0x3a8e024,0x2ccd05a,0x6114298,0x274d0b6,0x50642e5,0x4b930f3,0x62d5533,0x54c9737,0x42d273a,0x2ccd14f,0x671502c,0x3a8e047,0x3a8e05e,0x62d546f,0x2ccd08b,0x3b9608d,0x4b930de,0x54ccd35,0x5ccb155]⟩
private theorem c29 : r29.checked=true := by decide +kernel
private def r30 : Row := ⟨65,2,3,true,false,23,[]⟩
private theorem c30 : r30.checked=true := by decide +kernel
private def r31 : Row := ⟨65,2,3,true,true,13,[0x6714a94,0x274d09a,0x6115430,0x6715009,0x3a8e00a,0x3a8e00f,0x50642ed,0x308a902,0x4b90520,0x5c6300c,0x508c224,0x3089460,0x3111491,0x2749a98,0x394e2b6,0x50642df,0x2ccd13a,0x5ccc34f,0x42d0552,0x5061555,0x6715014,0x508c24c,0x5ccc28b,0x50642de,0x394e2ea,0x508c309,0x4b90521]⟩
private theorem c31 : r31.checked=true := by decide +kernel
private def r32 : Row := ⟨71,0,1,false,false,23,[]⟩
private theorem c32 : r32.checked=true := by decide +kernel
private def r33 : Row := ⟨71,0,1,false,true,22,[0x3435430,0x40d620a]⟩
private theorem c33 : r33.checked=true := by decide +kernel
private def r34 : Row := ⟨71,0,1,true,false,23,[]⟩
private theorem c34 : r34.checked=true := by decide +kernel
private def r35 : Row := ⟨71,0,1,true,true,23,[]⟩
private theorem c35 : r35.checked=true := by decide +kernel
private def r36 : Row := ⟨71,3,2,false,false,22,[0x5688230,0x6b1280a]⟩
private theorem c36 : r36.checked=true := by decide +kernel
private def r37 : Row := ⟨71,3,2,false,true,23,[]⟩
private theorem c37 : r37.checked=true := by decide +kernel
private def r38 : Row := ⟨71,3,2,true,false,23,[]⟩
private theorem c38 : r38.checked=true := by decide +kernel
private def r39 : Row := ⟨71,3,2,true,true,23,[]⟩
private theorem c39 : r39.checked=true := by decide +kernel
private def r40 : Row := ⟨72,1,0,false,false,23,[]⟩
private theorem c40 : r40.checked=true := by decide +kernel
private def r41 : Row := ⟨72,1,0,false,true,22,[0x3946230,0x5cc620a]⟩
private theorem c41 : r41.checked=true := by decide +kernel
private def r42 : Row := ⟨72,1,0,true,false,23,[]⟩
private theorem c42 : r42.checked=true := by decide +kernel
private def r43 : Row := ⟨72,1,0,true,true,0,[0x30a303e,0x4c6b046,0x30a3071,0x27350e5,0x1a9e31f,0x2735549]⟩
private theorem c43 : r43.checked=true := by decide +kernel
private def r44 : Row := ⟨78,3,0,false,false,23,[]⟩
private theorem c44 : r44.checked=true := by decide +kernel
private def r45 : Row := ⟨78,3,0,false,true,18,[0x58c6350,0x3546246]⟩
private theorem c45 : r45.checked=true := by decide +kernel
private def r46 : Row := ⟨78,3,0,true,false,23,[]⟩
private theorem c46 : r46.checked=true := by decide +kernel
private def r47 : Row := ⟨78,3,0,true,true,9,[0x446b016,0x46b5429,0x2a5e22f,0x20e3041,0x68c5492,0x20e312e]⟩
private theorem c47 : r47.checked=true := by decide +kernel

def rows2 : List Row := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47]

theorem checked2 : (rows2.all Row.checked)=true := by
  simp only [rows2,List.all_cons,List.all_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,Bool.true_and]

end Seven.Bounded.GrowthSupport
