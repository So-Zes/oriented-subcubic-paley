module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 22 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x1000001180602024080300010,0x5903,0,0xb1a4c084a56c188⟩
private theorem c0 : r0.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x10000011806020240c0100010,0x5912,0,0xb1a500288d6e604⟩
private theorem c1 : r1.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x10000011806020240c0200010,0x5902,0,0xb1a4c0848d6cc08⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x10000011806020240c0300000,0x5940,0,0xae2476608568d88⟩
private theorem c3 : r3.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x1000001180a0200400000301c,0x1584,0,0x446a244d0ac8c2d⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x1000001180a0200400000700c,0x584,0,0x446a24690ac8c2d⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x1000001180a020040c0300010,0x4581,0,0xc50ab3010acdd81⟩
private theorem c6 : r6.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x1000001180a020040c0304000,0x4580,0,0xc50ab3010acdd88⟩
private theorem c7 : r7.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x1000001180a0201400000300c,0x5814,0,0x95941d2511a8902⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x1000001180a0201400000500c,0x5831,0,0x7744891911a9103⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x1000001180a0201400000600c,0x5821,0,0x774489191d29803⟩
private theorem c10 : r10.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x1000001180a02014000007004,0x5830,0,0x774589801d2b070⟩
private theorem c11 : r11.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x1000001180a02014000007008,0x5820,0,0x774589801d2d818⟩
private theorem c12 : r12.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x1000001180a02014040304000,0x5831,0,0x77444b17142a0c4⟩
private theorem c13 : r13.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x1000001180a02014080304000,0x5830,0,0x77458ba01d2d0e0⟩
private theorem c14 : r14.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x1000001180a020140c0104000,0x1582,0,0x74ac051078862c⟩
private theorem c15 : r15.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x1000001180a020140c0204000,0x582,0,0x74b40290789625⟩
private theorem c16 : r16.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x1000001180a020140c0300000,0x4581,0,0xc50ab60d0acd780⟩
private theorem c17 : r17.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x1000001180a0202400000101c,0x5831,0,0x774589101d2b046⟩
private theorem c18 : r18.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x1000001180a0202400000201c,0x5821,0,0x774589101d2d803⟩
private theorem c19 : r19.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x1000001180a0202400000300c,0x5804,0,0x95941d2511a8910⟩
private theorem c20 : r20.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x1000001180a02024000003014,0x5830,0,0x774489c111a9118⟩
private theorem c21 : r21.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x1000001180a02024000003018,0x5820,0,0x774489c11d29818⟩
private theorem c22 : r22.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x1000001180a02024040300010,0x5831,0,0x77458b141d2d0c4⟩
private theorem c23 : r23.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x1000001180a02024080300010,0x5830,0,0x77444ba3142a0e0⟩
private theorem c24 : r24.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x1000001180a020240c0100010,0x1582,0,0x74b4045078962c⟩
private theorem c25 : r25.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x1000001180a020240c0200010,0x582,0,0x74ac0890788625⟩
private theorem c26 : r26.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x1000001180a020240c0300000,0x4580,0,0xc50ab6610acd780⟩
private theorem c27 : r27.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x1000001180c0200400000301c,0x5714,0,0x8e9412356328485⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x1000001180c0200400000700c,0x5704,0,0x8e9412a563284a8⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x1000001180c020040c0300010,0x5714,0,0x8e94362d03a86c5⟩
private theorem c30 : r30.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x1000001180c020040c0304000,0x5704,0,0x8e94366503a86e8⟩
private theorem c31 : r31.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x1000001180c0201400000300c,0x5741,0,0x7ac452156328481⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x1000001180c0201400000500c,0x3571,0,0x58ca5215a149b03⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x1000001180c0201400000600c,0x2715,0,0x52b152211381943⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x1000001180c02014000007004,0x3570,0,0x18cad221a14ea60⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x1000001180c02014000007008,0x2705,0,0x32b012a51385958⟩
private theorem c36 : r36.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x1000001180c02014040304000,0x5713,0,0xd2b48033222a0c4⟩
private theorem c37 : r37.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x1000001180c02014080304000,0x5703,0,0xd2b50047222d0e0⟩
private theorem c38 : r38.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x1000001180c020140c0104000,0x5271,0,0x78c46d0900e9c43⟩
private theorem c39 : r39.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x1000001180c020140c0204000,0x5270,0,0x78c5ad4101adc58⟩
private theorem c40 : r40.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x1000001180c020140c0300000,0x5714,0,0x8e94302503a86c4⟩
private theorem c41 : r41.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x1000001180c0202400000101c,0x3571,0,0x18cad205a14ea44⟩
private theorem c42 : r42.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x1000001180c0202400000201c,0x2715,0,0x32b012351385943⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x1000001180c0202400000300c,0x5740,0,0x7ac452a16328488⟩
private theorem c44 : r44.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x1000001180c02024000003014,0x3570,0,0x58ca52a1a149b18⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x1000001180c02024000003018,0x2705,0,0x52b152051381958⟩
private theorem c46 : r46.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x1000001180c02024040300010,0x5713,0,0xd2b5002b222d0c4⟩
private theorem c47 : r47.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x1000001180c02024080300010,0x5703,0,0xd2b48087222a0e0⟩
private theorem c48 : r48.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x1000001180c020240c0100010,0x5271,0,0x78c5ad0901adc43⟩
private theorem c49 : r49.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x1000001180c020240c0200010,0x5270,0,0x78c46d4100e9668⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x1000001180c020240c0300000,0x5704,0,0x8e94302503a86e0⟩
private theorem c51 : r51.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,8),(5,9),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x1000018000802010008005004,0x5106,1,0x28c1c159628d83468c1b088⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(1,2),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x1000018000802010008304000,0x6105,0,0x22a004a60743188⟩
private theorem c53 : r53.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x1000018000802020008001014,0x5016,1,0x28c1c14b628d832a8c1b081⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,4),(1,2),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x1000018000802020008300010,0x6015,0,0x22a004360743181⟩
private theorem c55 : r55.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x1000019000802010000005004,0x5106,2,0x630240ce8c1c0d1⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(1,2),(1,4),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x1000019000802010000304000,0x1560,0,0x21ac5418c0e0e8⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,1),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1000019000802020000001014,0x5016,2,0x6302407a8c1c0ca⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,4),(1,2),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x1000019000802020000300010,0x1506,0,0xc18b40458c090e8⟩
private theorem c59 : r59.HasChecks := ⟨[(0,4),(2,0),(2,1),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x1000800080e0200000800301c,0x6814,0,0x372812349d60485⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x1000800080e0200000800700c,0x6804,0,0x372812a49d604a8⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x1000800080e020000c8300010,0x1684,0,0x245c2d5a0a5826b⟩
private theorem c62 : r62.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x1000800080e020000c8304000,0x684,0,0x245c2dca0a5825d⟩
private theorem c63 : r63.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x1000800080e0201000800300c,0x6841,0,0xb5a252149d60481⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1000800080e0201000800500c,0x3816,0,0xb606d2359231b03⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1000800080e0201000800600c,0x2681,0,0x27591207046c541⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x1000800080e02010008007004,0x3806,0,0xb60712071225b18⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1000800080e02010008007008,0x2680,0,0x275992a0046b548⟩
private theorem c68 : r68.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x1000800080e02010048304000,0x6381,0,0xa7286d0881742c5⟩
private theorem c69 : r69.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x1000800080e02010088304000,0x6380,0,0x2729ad4081762e8⟩
private theorem c70 : r70.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x1000800080e020100c8104000,0x6812,0,0x1626c0321542604⟩
private theorem c71 : r71.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1000800080e020100c8204000,0x6802,0,0x162780449546620⟩
private theorem c72 : r72.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1000800080e020100c8300000,0x6841,0,0xb5a2760c91706c4⟩
private theorem c73 : r73.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1000800080e0202000800101c,0x3816,0,0xb60712231225b03⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x1000800080e0202000800201c,0x2681,0,0x27599214046b541⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x1000800080e0202000800300c,0x6840,0,0xb5a252a09d60488⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x1000800080e02020008003014,0x3806,0,0xb606d2a59231b18⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x1000800080e02020008003018,0x2680,0,0x27591223046c548⟩
private theorem c78 : r78.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x1000800080e02020048300010,0x6381,0,0x2729ad0881762c5⟩
private theorem c79 : r79.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x1000800080e02020088300010,0x6380,0,0xa7286d4081742e8⟩
private theorem c80 : r80.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1000800080e020200c8100010,0x6812,0,0x162780289546604⟩
private theorem c81 : r81.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x1000800080e020200c8200010,0x6802,0,0x1626c0861542620⟩
private theorem c82 : r82.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x1000800080e020200c8300000,0x6840,0,0xb5a2766091706e0⟩
private theorem c83 : r83.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(8,3),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1000800100c02010000006008,0x1605,2,0x8460a82cc080a19⟩
private theorem c84 : r84.HasChecks := ⟨[(0,3),(1,3),(1,4),(4,0),(4,9),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x1000800100c020100c0004000,0x6150,1,0x150cdc18ac62e84140c5c08⟩
private theorem c85 : r85.HasChecks := ⟨[(1,4),(3,0),(3,1),(4,0),(4,9),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x1000800100c02020000002018,0x1650,2,0xa0671022b089818⟩
private theorem c86 : r86.HasChecks := ⟨[(0,3),(0,4),(1,3),(4,1),(4,9),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x1000800100c020200c0000010,0x6150,1,0x150c9c184c626840c0c4c08⟩
private theorem c87 : r87.HasChecks := ⟨[(0,4),(3,0),(3,1),(4,1),(4,9),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x1000800100e0200000800301c,0x6714,0,0x3aa81b388370903⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,7),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x1000800100e0200000800700c,0x6704,0,0x3aa81bc48370918⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,7),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x1000800100e020000c8300010,0x6741,0,0xaea26b00a340d83⟩
private theorem c90 : r90.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x1000800100e020000c8304000,0x6740,0,0xaea26b00a340d98⟩
private theorem c91 : r91.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x1000800100e0201000800300c,0x6741,0,0xaea264088370902⟩
private theorem c92 : r92.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x1000800100e0201000800500c,0x3167,1,0x3206c759081af65190326ce⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x1000800100e0201000800600c,0x6721,0,0x3aa909188374206⟩
private theorem c94 : r94.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x1000800100e02010008007004,0x376,0,0x648c6e8ac0193a5⟩
private theorem c95 : r95.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(8,3),(9,6)],by decide +kernel⟩

def block21 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block21 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block21_checked (r : Entry) (h : r ∈ block21) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
