module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 27 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x1400001100e000140c0204000,0x6270,0,0xb8a9ad408173a50⟩
private theorem c0 : r0.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x1400001100e000140c0300000,0x7461,0,0x89116b031a21d83⟩
private theorem c1 : r1.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x1400001100e0002400000101c,0x3671,0,0x38d8d207206ba81⟩
private theorem c2 : r2.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x1400001100e0002400000201c,0x2716,0,0xb28612359235943⟩
private theorem c3 : r3.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x1400001100e0002400000300c,0x6074,0,0xb8a812358170689⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x1400001100e00024000003014,0x7036,0,0x69020e971a230a9⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x1400001100e00024000003018,0x276,0,0xa489a5699030c65⟩
private theorem c6 : r6.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x1400001100e00024040300010,0x6713,0,0x12a70028a343142⟩
private theorem c7 : r7.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x1400001100e00024080300010,0x6703,0,0x12a68084a3420e0⟩
private theorem c8 : r8.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x1400001100e000240c0100010,0x6271,0,0xb8a9ad088173a42⟩
private theorem c9 : r9.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x1400001100e000240c0200010,0x6270,0,0x38a8adc08172c58⟩
private theorem c10 : r10.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x1400001100e000240c0300000,0x7460,0,0x89116b031a21d98⟩
private theorem c11 : r11.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x140000118060000400000301c,0x5491,0,0x2e2549102469300⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x140000118060000400000700c,0x5490,0,0x2f2549802469300⟩
private theorem c13 : r13.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x14000011806000040c0300010,0x5491,0,0x33255b106d29ac0⟩
private theorem c14 : r14.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x14000011806000040c0304000,0x5490,0,0x33255b806d29ac0⟩
private theorem c15 : r15.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x140000118060001400000300c,0x4915,0,0xa880ad2ca545300⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x140000118060001400000500c,0x5931,0,0xae248910a16a046⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x140000118060001400000600c,0x5921,0,0xae248910ecaa803⟩
private theorem c18 : r18.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x1400001180600014000007004,0x5930,0,0xae258980a16b070⟩
private theorem c19 : r19.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x1400001180600014000007008,0x5920,0,0xae258980ecad818⟩
private theorem c20 : r20.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x1400001180600014040304000,0x5913,0,0xb1a48030a56a0c4⟩
private theorem c21 : r21.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x1400001180600014080304000,0x5903,0,0xb1a58084a56b188⟩
private theorem c22 : r22.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x14000011806000140c0104000,0x5912,0,0xb1a480308d6a604⟩
private theorem c23 : r23.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x14000011806000140c0204000,0x5902,0,0xb1a580448d6bc08⟩
private theorem c24 : r24.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x14000011806000140c0300000,0x4915,0,0xa500b62ca545b80⟩
private theorem c25 : r25.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x140000118060002400000101c,0x5931,0,0xae258910a16b046⟩
private theorem c26 : r26.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x140000118060002400000201c,0x5921,0,0xae258910ecad803⟩
private theorem c27 : r27.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x140000118060002400000300c,0x4905,0,0xa880ad64a545300⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x1400001180600024000003014,0x5930,0,0xae248980a16a070⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x1400001180600024000003018,0x5920,0,0xae248980ecaa818⟩
private theorem c30 : r30.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x1400001180600024040300010,0x5913,0,0xb1a58030a56b181⟩
private theorem c31 : r31.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x1400001180600024080300010,0x5903,0,0xb1a48084a56a0e0⟩
private theorem c32 : r32.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x14000011806000240c0100010,0x5912,0,0xb1a580308d6bc01⟩
private theorem c33 : r33.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x14000011806000240c0200010,0x5902,0,0xb1a480848d6a620⟩
private theorem c34 : r34.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x14000011806000240c0300000,0x4905,0,0xa500b664a545ac0⟩
private theorem c35 : r35.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x1400001180a0000400000301c,0x5814,0,0x77441b3b1428903⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x1400001180a0000400000700c,0x5804,0,0x77441bc71428918⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x1400001180a000040c0300010,0x5814,0,0xd59424371428d83⟩
private theorem c38 : r38.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x1400001180a000040c0304000,0x5804,0,0xd59424a71428d98⟩
private theorem c39 : r39.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x1400001180a0001400000300c,0x5841,0,0x9594640b1428902⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x1400001180a0001400000500c,0x5831,0,0x774509181d2a046⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x1400001180a0001400000600c,0x5821,0,0x774509181d29803⟩
private theorem c42 : r42.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x1400001180a00014000007004,0x5830,0,0x7745498111ae0a8⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x1400001180a00014000007008,0x8502,1,0x23a5e4297b442865378b230⟩
private theorem c44 : r44.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x1400001180a00014040304000,0x5831,0,0x77450b141d2a0c4⟩
private theorem c45 : r45.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x1400001180a00014080304000,0x5830,0,0xd634cd43142b188⟩
private theorem c46 : r46.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x1400001180a000140c0104000,0x1582,0,0x74b0046878862c⟩
private theorem c47 : r47.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x1400001180a000140c0204000,0x2508,0,0x406b3265078bb50⟩
private theorem c48 : r48.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x1400001180a000140c0300000,0x8451,0,0x69036b0254416c5⟩
private theorem c49 : r49.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x1400001180a0002400000101c,0x5831,0,0x7745491111ae085⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x1400001180a0002400000201c,0x8512,1,0x23a5e40d7b44282d378b206⟩
private theorem c51 : r51.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x1400001180a0002400000300c,0x5840,0,0x959464431428910⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x1400001180a00024000003014,0x5830,0,0x774509c01d2a070⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x1400001180a00024000003018,0x5820,0,0x774509c01d29818⟩
private theorem c54 : r54.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x1400001180a00024040300010,0x5831,0,0xd634cd0b142b181⟩
private theorem c55 : r55.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x1400001180a00024080300010,0x5830,0,0x77450ba01d2a0e0⟩
private theorem c56 : r56.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x1400001180a000240c0100010,0x2518,0,0x406b322d078bb42⟩
private theorem c57 : r57.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1400001180a000240c0200010,0x582,0,0x74b002a8788625⟩
private theorem c58 : r58.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x1400001180a000240c0300000,0x8450,0,0x69036b0254416e8⟩
private theorem c59 : r59.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x1400001180c0000400000301c,0x7415,0,0x29516b262a41280⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x1400001180c0000400000700c,0x7405,0,0x29516b262a41280⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x1400001180c000040c0300010,0x5714,0,0xce94362f2228b46⟩
private theorem c62 : r62.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x1400001180c000040c0304000,0x5704,0,0xce9436672228b70⟩
private theorem c63 : r63.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x1400001180c0001400000300c,0x5174,0,0x708412a700e8689⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1400001180c0001400000500c,0x3571,0,0x18ca5215a14ca81⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1400001180c0001400000600c,0x2715,0,0x32b0d2361381943⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x1400001180c00014000007004,0x3570,0,0x58cb92a1a14da60⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1400001180c00014000007008,0x2705,0,0x52b192a61385958⟩
private theorem c68 : r68.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x1400001180c00014040304000,0x5713,0,0xd2b4c0332229142⟩
private theorem c69 : r69.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x1400001180c00014080304000,0x5730,0,0x8e954e63222b150⟩
private theorem c70 : r70.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x1400001180c000140c0104000,0x5271,0,0x78c52d1901ac645⟩
private theorem c71 : r71.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1400001180c000140c0204000,0x7052,1,0x1378e2136b53408a2646021⟩
private theorem c72 : r72.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1400001180c000140c0300000,0x5741,0,0x8e94760f2228b42⟩
private theorem c73 : r73.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1400001180c0002400000101c,0x3571,0,0x58cb9215a14da44⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x1400001180c0002400000201c,0x2715,0,0x52b192361385943⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x1400001180c0002400000300c,0x5074,0,0x7084123700e8689⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x1400001180c00024000003014,0x3570,0,0x18ca52a1a14ca88⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x1400001180c00024000003018,0x2705,0,0x32b0d2a61381958⟩
private theorem c78 : r78.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x1400001180c00024040300010,0x5731,0,0x8e954e0f222b142⟩
private theorem c79 : r79.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x1400001180c00024080300010,0x5703,0,0xd2b4c0872229150⟩
private theorem c80 : r80.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1400001180c000240c0100010,0x7152,1,0x1378e21a6b534046264600c⟩
private theorem c81 : r81.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x1400001180c000240c0200010,0x5270,0,0x78c52dc101ac668⟩
private theorem c82 : r82.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x1400001180c000240c0300000,0x5740,0,0x8e9476632228b50⟩
private theorem c83 : r83.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,8),(5,9),(6,7),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1400018000800010008005004,0x615,1,0x8cc214b22a0833a0c41103⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(1,2),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(9,4),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x1400018000800010008304000,0x6150,0,0xa02383a08743188⟩
private theorem c85 : r85.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(4,0),(5,9),(7,5),(7,6),(9,4),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x1400018000800020008001014,0x1605,1,0x8cc215922a083c60c41118⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,4),(1,2),(2,7),(4,1),(5,9),(7,5),(7,6),(9,4),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x1400018000800020008300010,0x6051,0,0xa02383148743181⟩
private theorem c87 : r87.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(4,1),(5,9),(7,5),(7,6),(9,4),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x1400019000800010000005004,0x6105,2,0x831040cd0cc40d1⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(1,2),(1,4),(4,0),(5,9),(7,2),(7,5),(7,6),(9,4),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x1400019000800010000304000,0x1560,0,0xc21ac5428c0e0e8⟩
private theorem c89 : r89.HasChecks := ⟨[(1,4),(2,0),(2,1),(4,0),(5,9),(7,2),(7,5),(7,6),(9,4),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x1400019000800020000001014,0x6105,2,0x831140cc8cc50d1⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,4),(1,2),(4,1),(5,9),(7,2),(7,5),(7,6),(9,4),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x1400019000800020000300010,0x1560,0,0x21a45418c0c0e8⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,0),(2,1),(4,1),(5,9),(7,2),(7,5),(7,6),(9,4),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x1400800080e0000000800301c,0x8164,0,0xc91a30b6d81848d⟩
private theorem c92 : r92.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x1400800080e0000000800700c,0x8064,0,0xc91a30b6d8184a9⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x1400800080e000000c8300010,0x6814,0,0xb5a2362d91706c5⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x1400800080e000000c8304000,0x6804,0,0xb5a2366591706e8⟩
private theorem c95 : r95.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(5,9),(6,7),(8,3),(9,4),(9,6)],by decide +kernel⟩

def block26 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block26 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block26_checked (r : Entry) (h : r ∈ block26) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
