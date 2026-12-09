module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 11 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x8000012806020140c0204000,0x682,0,0x75940290671625⟩
private theorem c0 : r0.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r1 : Entry := ⟨0x8000012806020140c0300000,0x4681,0,0xc550b60d0a5d780⟩
private theorem c1 : r1.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r2 : Entry := ⟨0x80000128060202400000101c,0x6831,0,0x772989101d63046⟩
private theorem c2 : r2.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r3 : Entry := ⟨0x80000128060202400000201c,0x6821,0,0x772989101d65803⟩
private theorem c3 : r3.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0x80000128060202400000300c,0x6804,0,0x95a21d251170910⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0x800001280602024000003014,0x6830,0,0x772889c11171118⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0x800001280602024000003018,0x6820,0,0x772889c11d61818⟩
private theorem c6 : r6.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0x800001280602024040300010,0x6831,0,0x77298b141d650c4⟩
private theorem c7 : r7.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0x800001280602024080300010,0x6830,0,0x77284ba315420e0⟩
private theorem c8 : r8.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r9 : Entry := ⟨0x8000012806020240c0100010,0x1682,0,0x7594045067162c⟩
private theorem c9 : r9.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r10 : Entry := ⟨0x8000012806020240c0200010,0x682,0,0x758c0890670625⟩
private theorem c10 : r10.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r11 : Entry := ⟨0x8000012806020240c0300000,0x4680,0,0xc550b6610a5d780⟩
private theorem c11 : r11.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r12 : Entry := ⟨0x80000130060200400000301c,0x6714,0,0x8ea212356360485⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r13 : Entry := ⟨0x80000130060200400000700c,0x6704,0,0x8ea212a563604a8⟩
private theorem c13 : r13.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r14 : Entry := ⟨0x8000013006020040c0300010,0x6714,0,0x8ea2362d03706c5⟩
private theorem c14 : r14.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r15 : Entry := ⟨0x8000013006020040c0304000,0x6704,0,0x8ea2366503706e8⟩
private theorem c15 : r15.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r16 : Entry := ⟨0x80000130060201400000300c,0x6741,0,0x7aa852156360481⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r17 : Entry := ⟨0x80000130060201400000500c,0x3671,0,0x58d85215a069b03⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r18 : Entry := ⟨0x80000130060201400000600c,0x2716,0,0x528752211231943⟩
private theorem c18 : r18.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r19 : Entry := ⟨0x800001300602014000007004,0x3670,0,0x18d8d221a06ea60⟩
private theorem c19 : r19.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r20 : Entry := ⟨0x800001300602014000007008,0x2706,0,0x328612a51235958⟩
private theorem c20 : r20.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r21 : Entry := ⟨0x800001300602014040304000,0x6713,0,0xd2a6803323420c4⟩
private theorem c21 : r21.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r22 : Entry := ⟨0x800001300602014080304000,0x6703,0,0xd2a7004723450e0⟩
private theorem c22 : r22.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0x8000013006020140c0104000,0x6271,0,0x78a86d090159c43⟩
private theorem c23 : r23.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0x8000013006020140c0204000,0x6270,0,0x78a9ad410175c58⟩
private theorem c24 : r24.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0x8000013006020140c0300000,0x6714,0,0x8ea2302503706c4⟩
private theorem c25 : r25.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0x80000130060202400000101c,0x3671,0,0x18d8d205a06ea44⟩
private theorem c26 : r26.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0x80000130060202400000201c,0x2716,0,0x328612351235943⟩
private theorem c27 : r27.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0x80000130060202400000300c,0x6740,0,0x7aa852a16360488⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0x800001300602024000003014,0x3670,0,0x58d852a1a069b18⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0x800001300602024000003018,0x2706,0,0x528752051231958⟩
private theorem c30 : r30.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0x800001300602024040300010,0x6713,0,0xd2a7002b23450c4⟩
private theorem c31 : r31.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0x800001300602024080300010,0x6703,0,0xd2a6808723420e0⟩
private theorem c32 : r32.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r33 : Entry := ⟨0x8000013006020240c0100010,0x6271,0,0x78a9ad090175c43⟩
private theorem c33 : r33.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r34 : Entry := ⟨0x8000013006020240c0200010,0x6270,0,0x78a86d410159668⟩
private theorem c34 : r34.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r35 : Entry := ⟨0x8000013006020240c0300000,0x6704,0,0x8ea2302503706e0⟩
private theorem c35 : r35.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r36 : Entry := ⟨0x80000138020200400000301c,0x5814,0,0x37441b3891a8903⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r37 : Entry := ⟨0x80000138020200400000700c,0x5804,0,0x37441bc491a8918⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r38 : Entry := ⟨0x8000013802020040c0300010,0x5841,0,0xb5945d009428d83⟩
private theorem c38 : r38.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r39 : Entry := ⟨0x8000013802020040c0304000,0x5840,0,0xb5945d009428d98⟩
private theorem c39 : r39.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r40 : Entry := ⟨0x80000138020201400000300c,0x5841,0,0xb594640891a8902⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r41 : Entry := ⟨0x80000138020201400000500c,0x5831,0,0x3745091891ac046⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r42 : Entry := ⟨0x80000138020201400000600c,0x2158,1,0x3054cad90152f65183826ce⟩
private theorem c42 : r42.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r43 : Entry := ⟨0x800001380202014000007004,0x5830,0,0x1634c9c091ae0a8⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r44 : Entry := ⟨0x800001380202014000007008,0x285,0,0x64e0758a88c1c65⟩
private theorem c44 : r44.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r45 : Entry := ⟨0x800001380202014040304000,0x5831,0,0xb5944d08942c181⟩
private theorem c45 : r45.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r46 : Entry := ⟨0x800001380202014080304000,0x5830,0,0x1634cd42142b188⟩
private theorem c46 : r46.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r47 : Entry := ⟨0x8000013802020140c0104000,0x1582,0,0x274b00460ac862c⟩
private theorem c47 : r47.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r48 : Entry := ⟨0x8000013802020140c0204000,0x5208,0,0x21e5350481ae668⟩
private theorem c48 : r48.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0x8000013802020140c0300000,0x5841,0,0xb7445b149428d81⟩
private theorem c49 : r49.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0x80000138020202400000101c,0x5831,0,0x1634c91891ae085⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0x80000138020202400000201c,0x1285,0,0x64e0755288c1c6c⟩
private theorem c51 : r51.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0x80000138020202400000300c,0x5840,0,0xb594644091a8910⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0x800001380202024000003014,0x5830,0,0x374509c091ac070⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0x800001380202024000003018,0x2058,1,0x3054cacb0152f68983826f1⟩
private theorem c54 : r54.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0x800001380202024040300010,0x5831,0,0x1634cd0a142b181⟩
private theorem c55 : r55.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0x800001380202024080300010,0x5830,0,0xb5944d40942c188⟩
private theorem c56 : r56.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0x8000013802020240c0100010,0x5218,0,0x21e5352081ae645⟩
private theorem c57 : r57.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0x8000013802020240c0200010,0x582,0,0x274b002a0ac8625⟩
private theorem c58 : r58.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0x8000013802020240c0300000,0x5840,0,0xb7445ba09428d88⟩
private theorem c59 : r59.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0x80000138040200400000301c,0x5714,0,0x3ac41234e328485⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0x80000138040200400000700c,0x5704,0,0x3ac412a4e3284a8⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0x8000013804020040c0300010,0x1574,0,0x20ea2d5a50c826b⟩
private theorem c62 : r62.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0x8000013804020040c0304000,0x574,0,0x20ea2dca50c825d⟩
private theorem c63 : r63.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0x80000138040201400000300c,0x5741,0,0xae945214e328481⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0x80000138040201400000500c,0x3571,0,0x38cb1207214ca81⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0x80000138040201400000600c,0x2715,0,0xb2b0d2359381943⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0x800001380402014000007004,0x3570,0,0x38cb92a0214ba88⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0x800001380402014000007008,0x2705,0,0xb2b112071305958⟩
private theorem c68 : r68.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0x800001380402014040304000,0x5713,0,0x12b4c032222a0c4⟩
private theorem c69 : r69.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0x800001380402014080304000,0x5703,0,0x12b58044a22e0e0⟩
private theorem c70 : r70.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0x8000013804020140c0104000,0x5271,0,0xb8c46d0881ac645⟩
private theorem c71 : r71.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0x8000013804020140c0204000,0x5270,0,0x38c5ad4081ae668⟩
private theorem c72 : r72.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0x8000013804020140c0300000,0x5741,0,0xae94760c83a86c4⟩
private theorem c73 : r73.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0x80000138040202400000101c,0x3571,0,0x38cb9214214ba81⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0x80000138040202400000201c,0x2715,0,0xb2b112231305943⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0x80000138040202400000300c,0x5740,0,0xae9452a0e328488⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0x800001380402024000003014,0x3570,0,0x38cb1223214ca88⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0x800001380402024000003018,0x2705,0,0xb2b0d2a59381958⟩
private theorem c78 : r78.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0x800001380402024040300010,0x5713,0,0x12b58028a22e0c4⟩
private theorem c79 : r79.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0x800001380402024080300010,0x5703,0,0x12b4c086222a0e0⟩
private theorem c80 : r80.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0x8000013804020240c0100010,0x5271,0,0x38c5ad0881ae645⟩
private theorem c81 : r81.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0x8000013804020240c0200010,0x5270,0,0xb8c46d4081ac668⟩
private theorem c82 : r82.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r83 : Entry := ⟨0x8000013804020240c0300000,0x5740,0,0xae94766083a86e0⟩
private theorem c83 : r83.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r84 : Entry := ⟨0x800018200002010008005004,0x6105,1,0x28cc415962e183468cc3088⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(1,2),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(9,5)],by decide +kernel⟩
private def r85 : Entry := ⟨0x800018200002010008304000,0x6105,0,0x62a184a70745188⟩
private theorem c85 : r85.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(9,5)],by decide +kernel⟩
private def r86 : Entry := ⟨0x800018200002020008001014,0x6015,1,0x28cc414b62e1832a8cc3081⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,4),(1,2),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(9,5)],by decide +kernel⟩
private def r87 : Entry := ⟨0x800018200002020008300010,0x6015,0,0x62a184370745181⟩
private theorem c87 : r87.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(9,5)],by decide +kernel⟩
private def r88 : Entry := ⟨0x800019200002010000005004,0x6105,2,0x631040ce8cc40d1⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(1,2),(1,4),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(9,5)],by decide +kernel⟩
private def r89 : Entry := ⟨0x800019200002010000304000,0x1650,0,0x252c5418c460e8⟩
private theorem c89 : r89.HasChecks := ⟨[(1,4),(2,0),(2,1),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(9,5)],by decide +kernel⟩
private def r90 : Entry := ⟨0x800019200002020000001014,0x6015,2,0x6310407a8cc40ca⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,4),(1,2),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(9,5)],by decide +kernel⟩
private def r91 : Entry := ⟨0x800019200002020000300010,0x1605,0,0xc1d140458c410e8⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,0),(2,1),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(9,5)],by decide +kernel⟩
private def r92 : Entry := ⟨0x80080018060200000800301c,0x6941,0,0xada461008d68903⟩
private theorem c92 : r92.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r93 : Entry := ⟨0x80080018060200000800700c,0x6940,0,0xada461008d68918⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r94 : Entry := ⟨0x8008001806020000c8300010,0x6941,0,0xada46e00a168d83⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r95 : Entry := ⟨0x8008001806020000c8304000,0x6940,0,0xada46e00a168d98⟩
private theorem c95 : r95.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩

def block10 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block10 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block10_checked (r : Entry) (h : r ∈ block10) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
