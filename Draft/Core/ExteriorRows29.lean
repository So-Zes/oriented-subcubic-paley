module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 30 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x140481800080000000800301c,0x5184,0,0x64d410b7086848d⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x140481800080000000800700c,0x5084,0,0x64d410b708684a9⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x14048180008000000c8300010,0x8514,0,0xc8ba2436d088d83⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x14048180008000000c8304000,0x8504,0,0xc8ba3666d088d98⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x140481800080001000800300c,0x8541,0,0xc8ba6409dc08481⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x140481800080001000800500c,0x5381,0,0x84d46c0c072a244⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x140481800080001000800600c,0x2851,0,0x566312051cc4541⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x1404818000800010008007004,0x5380,0,0x64d56c61072e260⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x1404818000800010008007008,0x2850,0,0x5662d2209cc3548⟩
private theorem c8 : r8.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x1404818000800010048304000,0x1385,0,0x2730ed408a8226b⟩
private theorem c9 : r9.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x1404818000800010088304000,0x3850,0,0x566393811cc6b50⟩
private theorem c10 : r10.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x14048180008000100c8104000,0x5821,0,0xd684710c12a9a02⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x14048180008000100c8204000,0x5820,0,0x7685716112ee620⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x14048180008000100c8300000,0x8541,0,0x9ca760ed088d81⟩
private theorem c13 : r13.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x140481800080002000800101c,0x5381,0,0x64d56c0d072e244⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x140481800080002000800201c,0x2851,0,0x5662d2049cc3541⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x140481800080002000800300c,0x8540,0,0xc8ba6441dc08488⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x1404818000800020008003014,0x5380,0,0x84d46c60072a260⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x1404818000800020008003018,0x2850,0,0x566312211cc4548⟩
private theorem c18 : r18.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x1404818000800020048300010,0x3851,0,0x566393111cc6b42⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x1404818000800020088300010,0x385,0,0x2730ed088a8225d⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x14048180008000200c8100010,0x5821,0,0x7685710d12ee604⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x14048180008000200c8200010,0x5820,0,0xd684716012a9a10⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x14048180008000200c8300000,0x8540,0,0x9ca7662d088d88⟩
private theorem c23 : r23.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x1406000000800014000006008,0x615,1,0xe0c2a0b3420983a6041803⟩
private theorem c24 : r24.HasChecks := ⟨[(0,3),(1,3),(1,4),(3,8),(4,0),(5,9),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x14060000008000140c0004000,0x6150,0,0xa02398a0b143c08⟩
private theorem c25 : r25.HasChecks := ⟨[(1,4),(3,0),(3,1),(3,8),(4,0),(5,9),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x1406000000800024000002018,0x1605,1,0xe0c2a19342098c66041818⟩
private theorem c26 : r26.HasChecks := ⟨[(0,3),(0,4),(1,3),(3,8),(4,1),(5,9),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x14060000008000240c0000010,0x6051,0,0xa0239814b143c01⟩
private theorem c27 : r27.HasChecks := ⟨[(0,4),(3,0),(3,1),(3,8),(4,1),(5,9),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x140600900080000400000301c,0x6174,0,0xa4a602b5c14848d⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x140600900080000400000700c,0x6074,0,0xa4a602b5c1484a9⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x14060090008000040c0300010,0x6174,0,0xa4a623b5915090d⟩
private theorem c30 : r30.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x14060090008000040c0304000,0x6074,0,0xa4a623b59150929⟩
private theorem c31 : r31.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x140600900080001400000300c,0x7164,0,0xc11836a9da10689⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x140600900080001400000500c,0x7613,0,0x315c83384a71085⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x140600900080001400000600c,0x6271,0,0x4a6650cb162244⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x1406009000800014000007004,0x3607,0,0x705212a70063a88⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x1406009000800014000007008,0x2760,0,0x9a9192a1d215360⟩
private theorem c36 : r36.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x1406009000800014040304000,0x6731,0,0x16ac4e0e1351142⟩
private theorem c37 : r37.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x1406009000800014080304000,0x6730,0,0x36a14e6213550e0⟩
private theorem c38 : r38.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x14060090008000140c0104000,0x1276,0,0xb887ad41d01026a⟩
private theorem c39 : r39.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x14060090008000140c0204000,0x276,0,0xb8862dc9d014255⟩
private theorem c40 : r40.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x14060090008000140c0300000,0x7641,0,0x8556760f0a50d81⟩
private theorem c41 : r41.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x140600900080002400000101c,0x3617,0,0x705212370063a81⟩
private theorem c42 : r42.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x140600900080002400000201c,0x2761,0,0x9a919215d215344⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x140600900080002400000300c,0x7064,0,0xc1183655da10689⟩
private theorem c44 : r44.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x1406009000800024000003014,0x7603,0,0x315c83c44a710a8⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x1406009000800024000003018,0x6270,0,0x4a66560b162260⟩
private theorem c46 : r46.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x1406009000800024040300010,0x6731,0,0x36a14e0e13550c4⟩
private theorem c47 : r47.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x1406009000800024080300010,0x6730,0,0x16ac4e621351150⟩
private theorem c48 : r48.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x14060090008000240c0100010,0x1276,0,0xb8862d59d01426a⟩
private theorem c49 : r49.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x14060090008000240c0200010,0x276,0,0xb887ad09d010255⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x14060090008000240c0300000,0x7640,0,0x855676630a50d88⟩
private theorem c51 : r51.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x140601100080000400000301c,0x5174,0,0x64d402b7406848d⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x140601100080000400000700c,0x5074,0,0x64d402b740684a9⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x14060110008000040c0300010,0x7514,0,0xc53a243a8a88d83⟩
private theorem c54 : r54.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x14060110008000040c0304000,0x7504,0,0xc53a24c68a88d98⟩
private theorem c55 : r55.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x140601100080001400000300c,0x7541,0,0xc53a6409ea08481⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x140601100080001400000500c,0x3751,0,0x52e3120562c4a81⟩
private theorem c57 : r57.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x140601100080001400000600c,0x5271,0,0xc4b4650c312a244⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x1406011000800014000007004,0x3750,0,0x52e2d220e2c3a88⟩
private theorem c59 : r59.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x1406011000800014000007008,0x5270,0,0x64d56561312e260⟩
private theorem c60 : r60.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x1406011000800014040304000,0x5731,0,0xd6844e0c12a9142⟩
private theorem c61 : r61.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x1406011000800014080304000,0x5730,0,0x76854e6112ee0e0⟩
private theorem c62 : r62.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x14060110008000140c0104000,0x1275,0,0x38b0ed40d08226b⟩
private theorem c63 : r63.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x14060110008000140c0204000,0x2750,0,0x52e39a8162c6b50⟩
private theorem c64 : r64.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x14060110008000140c0300000,0x7541,0,0xd4a760e8a88d81⟩
private theorem c65 : r65.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x140601100080002400000101c,0x3751,0,0x52e2d204e2c3a81⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x140601100080002400000201c,0x5271,0,0x64d5650d312e244⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x140601100080002400000300c,0x7540,0,0xc53a6441ea08488⟩
private theorem c68 : r68.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x1406011000800024000003014,0x3750,0,0x52e3122162c4a88⟩
private theorem c69 : r69.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x1406011000800024000003018,0x5270,0,0xc4b46560312a260⟩
private theorem c70 : r70.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x1406011000800024040300010,0x5731,0,0x76854e0d12ee0c4⟩
private theorem c71 : r71.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1406011000800024080300010,0x5730,0,0xd6844e6012a9150⟩
private theorem c72 : r72.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x14060110008000240c0100010,0x2751,0,0x52e39a1162c6b42⟩
private theorem c73 : r73.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x14060110008000240c0200010,0x275,0,0x38b0ed08d08225d⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x14060110008000240c0300000,0x7540,0,0xd4a76628a88d88⟩
private theorem c75 : r75.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x140601900000000400000301c,0x5491,0,0x2425640c12a9880⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x140601900000000400000700c,0x5490,0,0x2425646012a9880⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x14060190000000040c0300010,0x5491,0,0x22a5760412a9cc0⟩
private theorem c78 : r78.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x14060190000000040c0304000,0x5490,0,0x22a5762012a9cc0⟩
private theorem c79 : r79.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x140601900000001400000300c,0x4915,0,0xb7009b38b745300⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x140601900000001400000500c,0x5931,0,0xb4248910976a103⟩
private theorem c81 : r81.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x140601900000001400000600c,0x5921,0,0xb4248910976a803⟩
private theorem c82 : r82.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x1406019000000014000007004,0x5930,0,0xb4258980996b070⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1406019000000014000007008,0x5920,0,0xb4258980976d818⟩
private theorem c84 : r84.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x1406019000000014040304000,0x5913,0,0xa6a4803092aa0c4⟩
private theorem c85 : r85.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x1406019000000014080304000,0x5903,0,0xa6a5804492ab150⟩
private theorem c86 : r86.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x14060190000000140c0104000,0x5912,0,0xa6a48030c76a604⟩
private theorem c87 : r87.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x14060190000000140c0204000,0x5902,0,0xa6a58044976bc08⟩
private theorem c88 : r88.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x14060190000000140c0300000,0x4915,0,0xae80b62cb745d40⟩
private theorem c89 : r89.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x140601900000002400000101c,0x5931,0,0xb4258910996b046⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x140601900000002400000201c,0x5921,0,0xb4258910976d803⟩
private theorem c91 : r91.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x140601900000002400000300c,0x4905,0,0xb7009bc4b745300⟩
private theorem c92 : r92.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x1406019000000024000003014,0x5930,0,0xb4248980976a118⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x1406019000000024000003018,0x5920,0,0xb4248980976a818⟩
private theorem c94 : r94.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x1406019000000024040300010,0x5913,0,0xa6a5803092ab142⟩
private theorem c95 : r95.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩

def block29 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block29 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block29_checked (r : Entry) (h : r ∈ block29) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
