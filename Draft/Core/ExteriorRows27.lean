module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 28 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x1400800080e0001000800300c,0x6184,0,0xa72812a581704c9⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x1400800080e0001000800500c,0x1386,0,0xc488ee5182303ac⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x1400800080e0001000800600c,0x8126,0,0x690231b3522340d⟩
private theorem c2 : r2.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x1400800080e00010008007004,0x3806,0,0xb60612a59235b18⟩
private theorem c3 : r3.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x1400800080e00010008007008,0x2680,0,0x2758d223046b548⟩
private theorem c4 : r4.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x1400800080e00010048304000,0x6381,0,0xa728ad188172383⟩
private theorem c5 : r5.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x1400800080e00010088304000,0x6380,0,0xa729ad408173350⟩
private theorem c6 : r6.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x1400800080e000100c8104000,0x6812,0,0x162680309542604⟩
private theorem c7 : r7.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x1400800080e000100c8204000,0x6802,0,0x162700449543a10⟩
private theorem c8 : r8.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x1400800080e000100c8300000,0x8461,0,0x89115d035221d83⟩
private theorem c9 : r9.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x1400800080e0002000800101c,0x3816,0,0xb60612359235b03⟩
private theorem c10 : r10.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x1400800080e0002000800201c,0x2681,0,0x2758d207046b541⟩
private theorem c11 : r11.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x1400800080e0002000800300c,0x6084,0,0xa728123581704c9⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x1400800080e00020008003014,0x386,0,0xc488ee8982303a5⟩
private theorem c13 : r13.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x1400800080e00020008003018,0x8026,0,0x690231975223429⟩
private theorem c14 : r14.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x1400800080e00020048300010,0x6381,0,0xa729ad088173342⟩
private theorem c15 : r15.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x1400800080e00020088300010,0x6380,0,0x2728adc08172398⟩
private theorem c16 : r16.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x1400800080e000200c8100010,0x6812,0,0x162700289543a02⟩
private theorem c17 : r17.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x1400800080e000200c8200010,0x6802,0,0x162680849542620⟩
private theorem c18 : r18.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x1400800080e000200c8300000,0x8460,0,0x89115d035221d98⟩
private theorem c19 : r19.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x1400800100c00010000006008,0x1560,2,0x203cd0223055818⟩
private theorem c20 : r20.HasChecks := ⟨[(0,3),(1,3),(1,4),(4,0),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x1400800100c000100c0004000,0x1560,1,0x2505dc18cc14e8c1a00dc18⟩
private theorem c21 : r21.HasChecks := ⟨[(1,4),(3,0),(3,1),(4,0),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x1400800100c00020000002018,0x1605,2,0x4461282cc082a19⟩
private theorem c22 : r22.HasChecks := ⟨[(0,3),(0,4),(1,3),(4,1),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x1400800100c000200c0000010,0x561,1,0x2505dc03cc14e819a00dc03⟩
private theorem c23 : r23.HasChecks := ⟨[(0,4),(3,0),(3,1),(4,1),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x1400800100e0000000800301c,0x6714,0,0xbaa81b398370903⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x1400800100e0000000800700c,0x6704,0,0xbaa81bc58370918⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x1400800100e000000c8300010,0x7164,0,0xc91a19b5aa0890d⟩
private theorem c26 : r26.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x1400800100e000000c8304000,0x7064,0,0xc91a19b5aa08929⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x1400800100e0001000800300c,0x6714,0,0xaea22b258370902⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x1400800100e0001000800500c,0x6731,0,0x12a68918e362103⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x1400800100e0001000800600c,0x6721,0,0x12a689188372206⟩
private theorem c30 : r30.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x1400800100e00010008007004,0x6730,0,0xb2a78980e365118⟩
private theorem c31 : r31.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x1400800100e00010008007008,0x6720,0,0xb2a789808373230⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x1400800100e00010048304000,0x1673,0,0x38d8c05030720ec⟩
private theorem c33 : r33.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x1400800100e00010088304000,0x673,0,0x38d9402830710e5⟩
private theorem c34 : r34.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x1400800100e000100c8104000,0x6721,0,0x12a66908a342604⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x1400800100e000100c8204000,0x6720,0,0xaea3a940a343c08⟩
private theorem c36 : r36.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x1400800100e000100c8300000,0x7461,0,0x89115d031a216c5⟩
private theorem c37 : r37.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x1400800100e0002000800101c,0x6731,0,0xb2a78910e365103⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x1400800100e0002000800201c,0x6721,0,0xb2a789108373206⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x1400800100e0002000800300c,0x6704,0,0xaea22b258370910⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x1400800100e00020008003014,0x6730,0,0x12a689c0e362118⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x1400800100e00020008003018,0x6720,0,0x12a689c08372230⟩
private theorem c42 : r42.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x1400800100e00020048300010,0x1673,0,0x38d9404430710ec⟩
private theorem c43 : r43.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x1400800100e00020088300010,0x673,0,0x38d8c08830720e5⟩
private theorem c44 : r44.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x1400800100e000200c8100010,0x6721,0,0xaea3a908a343c01⟩
private theorem c45 : r45.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x1400800100e000200c8200010,0x6720,0,0x12a66940a342620⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x1400800100e000200c8300000,0x7460,0,0x89115d031a216e8⟩
private theorem c47 : r47.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x140080018060000000800301c,0x5491,0,0x2f25640c6d29280⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x140080018060000000800700c,0x5490,0,0x2f2564606d29280⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x14008001806000000c8300010,0x5491,0,0x3a255b106d29740⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x14008001806000000c8304000,0x5490,0,0x3a255b806d29740⟩
private theorem c51 : r51.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x140080018060001000800300c,0x4915,0,0xa6009b38a545840⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x140080018060001000800500c,0x5931,0,0xb1a48910ecaa103⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x140080018060001000800600c,0x5921,0,0xb9a48910856a206⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x1400800180600010008007004,0x5930,0,0xb1a58980ecad118⟩
private theorem c55 : r55.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x1400800180600010008007008,0x5920,0,0xb1a58980856b230⟩
private theorem c56 : r56.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x1400800180600010048304000,0x5913,0,0xae248030e16a0c4⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1400800180600010088304000,0x5903,0,0xae258044e16b188⟩
private theorem c58 : r58.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x14008001806000100c8104000,0x5912,0,0xae248030a56a604⟩
private theorem c59 : r59.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x14008001806000100c8204000,0x5902,0,0xae258084a56bc08⟩
private theorem c60 : r60.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x14008001806000100c8300000,0x4915,0,0xa880b62ca545d40⟩
private theorem c61 : r61.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x140080018060002000800101c,0x5931,0,0xb1a58910ecad103⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x140080018060002000800201c,0x5921,0,0xb1a58910856b206⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x140080018060002000800300c,0x4905,0,0xa6009bc4a545840⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1400800180600020008003014,0x5930,0,0xb1a48980ecaa118⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1400800180600020008003018,0x5920,0,0xb9a48980856a230⟩
private theorem c66 : r66.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x1400800180600020048300010,0x5913,0,0xae258030e16b181⟩
private theorem c67 : r67.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1400800180600020088300010,0x5903,0,0xae248084e16a0e0⟩
private theorem c68 : r68.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x14008001806000200c8100010,0x5912,0,0xae258030a56bc01⟩
private theorem c69 : r69.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x14008001806000200c8200010,0x5902,0,0xae248084a56a620⟩
private theorem c70 : r70.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x14008001806000200c8300000,0x4905,0,0xa880b664a545740⟩
private theorem c71 : r71.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1400800180a0000000800301c,0x8415,0,0x29515d265441440⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1400800180a0000000800700c,0x8405,0,0x29515d265441440⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1400800180a000000c8300010,0x5814,0,0xd594362f1428b46⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x1400800180a000000c8304000,0x5804,0,0xd59436671428b70⟩
private theorem c75 : r75.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x1400800180a0001000800300c,0x5184,0,0x660412a700e84c9⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x1400800180a0001000800500c,0x3815,0,0x3630d2361381b03⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x1400800180a0001000800600c,0x2581,0,0x74a5215854c541⟩
private theorem c78 : r78.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x1400800180a00010008007004,0x3805,0,0x563192a61385b18⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x1400800180a00010008007008,0x2580,0,0x474b92a1854d360⟩
private theorem c80 : r80.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1400800180a00010048304000,0x5381,0,0x67452d1901ac2c5⟩
private theorem c81 : r81.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x1400800180a00010088304000,0x8053,1,0x1378e053795340893386021⟩
private theorem c82 : r82.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x1400800180a000100c8104000,0x5812,0,0xd634c0331429a02⟩
private theorem c83 : r83.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1400800180a000100c8204000,0x5820,0,0x95957163142ba10⟩
private theorem c84 : r84.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x1400800180a000100c8300000,0x5841,0,0x9594760f1428b42⟩
private theorem c85 : r85.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x1400800180a0002000800101c,0x3815,0,0x563192361385b03⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x1400800180a0002000800201c,0x2581,0,0x474b9215854d344⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x1400800180a0002000800300c,0x5084,0,0x6604123700e84c9⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x1400800180a00020008003014,0x3805,0,0x3630d2a61381b18⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x1400800180a00020008003018,0x2580,0,0x74a52a1854c548⟩
private theorem c90 : r90.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x1400800180a00020048300010,0x8153,1,0x1378e05a79534045338600c⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x1400800180a00020088300010,0x5380,0,0x67452dc101ac2e8⟩
private theorem c92 : r92.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x1400800180a000200c8100010,0x5821,0,0x9595710f142ba02⟩
private theorem c93 : r93.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x1400800180a000200c8200010,0x5802,0,0xd634c0871429a10⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x1400800180a000200c8300000,0x5840,0,0x959476631428b50⟩
private theorem c95 : r95.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩

def block27 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block27 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block27_checked (r : Entry) (h : r ∈ block27) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
