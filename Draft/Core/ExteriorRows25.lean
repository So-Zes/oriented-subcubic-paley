module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 26 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x100681000080200000800301c,0x7514,0,0x453a2d2d4b88246⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x100681000080200000800700c,0x7504,0,0x453a2d654b88270⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x10068100008020000c8300010,0x1754,0,0x52e2094cb34092d⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x10068100008020000c8304000,0x754,0,0x52e20968b34092d⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x100681000080201000800300c,0x4751,0,0x7a82891162c5300⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x100681000080201000800500c,0x5137,0,0x60448eb0312d0ce⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x100681000080201000800600c,0x1725,0,0x96e0f152334202e⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x1006810000802010008007004,0x7530,0,0x516b4982ea0b070⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x1006810000802010008007008,0x725,0,0x56e07188b34401d⟩
private theorem c8 : r8.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x1006810000802010048304000,0x7513,0,0xd4ac031ea0a0c4⟩
private theorem c9 : r9.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x1006810000802010088304000,0x7503,0,0xd4b8045ea0e0e0⟩
private theorem c10 : r10.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x10068100008020100c8104000,0x5721,0,0x7684710d12e9a02⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x10068100008020100c8204000,0x5720,0,0xd685716012aba10⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x10068100008020100c8300000,0x5471,0,0xc4b55e013129b42⟩
private theorem c13 : r13.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x100681000080202000800101c,0x7531,0,0x516b4912ea0b046⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x100681000080202000800201c,0x1725,0,0x56e07150b34402b⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x100681000080202000800300c,0x4750,0,0x7a82898162c5300⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x1006810000802020008003014,0x5037,0,0x60448e94312d0f1⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x1006810000802020008003018,0x725,0,0x96e0f18a3342035⟩
private theorem c18 : r18.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x1006810000802020048300010,0x7513,0,0xd4b8029ea0e0c4⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x1006810000802020088300010,0x7503,0,0xd4ac085ea0a0e0⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x10068100008020200c8100010,0x5721,0,0xd685710c12aba02⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x10068100008020200c8200010,0x5720,0,0x7684716112e9a10⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x10068100008020200c8300000,0x5470,0,0xc4b55e013129b50⟩
private theorem c23 : r23.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x100681800000200000800301c,0x5941,0,0xa0a44c009768485⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x100681800000200000800700c,0x5940,0,0xa0a44c0097684a8⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x10068180000020000c8300010,0x5941,0,0xb424730099686c5⟩
private theorem c26 : r26.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x10068180000020000c8304000,0x5940,0,0xb424730099686e8⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x100681800000201000800300c,0x5941,0,0xa0a4640c9768481⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x100681800000201000800500c,0x5931,0,0xa2a50918b76c085⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x100681800000201000800600c,0x5921,0,0xa2a5091892ac405⟩
private theorem c30 : r30.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x1006818000002010008007004,0x5930,0,0xa2a4c9c0b76e0a8⟩
private theorem c31 : r31.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x1006818000002010008007008,0x5920,0,0xa2a4c9c092ae428⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x1006818000002010048304000,0x5913,0,0xb4a4c030b36c181⟩
private theorem c33 : r33.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x1006818000002010088304000,0x5903,0,0xb4a50044b96e0e0⟩
private theorem c34 : r34.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x10068180000020100c8104000,0x5912,0,0xb4a4c030c36cc01⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x10068180000020100c8204000,0x5902,0,0xb4a5004492ae620⟩
private theorem c36 : r36.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x10068180000020100c8300000,0x5941,0,0xb424760c99686c4⟩
private theorem c37 : r37.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x100681800000202000800101c,0x5931,0,0xa2a4c918b76e085⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x100681800000202000800201c,0x5921,0,0xa2a4c91892ae405⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x100681800000202000800300c,0x5940,0,0xa0a464609768488⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x1006818000002020008003014,0x5930,0,0xa2a509c0b76c0a8⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x1006818000002020008003018,0x5920,0,0xa2a509c092ac428⟩
private theorem c42 : r42.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x1006818000002020048300010,0x5913,0,0xb4a50028b96e0c4⟩
private theorem c43 : r43.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x1006818000002020088300010,0x5903,0,0xb4a4c084b36c188⟩
private theorem c44 : r44.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x10068180000020200c8100010,0x5912,0,0xb4a5002892ae604⟩
private theorem c45 : r45.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x10068180000020200c8200010,0x5902,0,0xb4a4c084c36cc08⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x10068180000020200c8300000,0x5940,0,0xb424766099686e0⟩
private theorem c47 : r47.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x1400000080a00010008005004,0x6105,2,0x811040cd08c40d1⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(1,2),(1,4),(2,7),(4,0),(5,7),(5,9),(6,7),(9,4),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x1400000080a00010008304000,0x1560,2,0x203cc6220655198⟩
private theorem c49 : r49.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(4,0),(5,7),(5,9),(6,7),(9,4),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x1400000080a00020008001014,0x6105,2,0x811140cc88c50d1⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,4),(1,2),(2,7),(4,1),(5,7),(5,9),(6,7),(9,4),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x1400000080a00020008300010,0x561,2,0x203cc6060655183⟩
private theorem c51 : r51.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(4,1),(5,7),(5,9),(6,7),(9,4),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x1400000100c00014000006008,0x6105,2,0x881040cd40c4611⟩
private theorem c52 : r52.HasChecks := ⟨[(0,3),(1,3),(1,4),(3,8),(4,0),(5,8),(5,9),(6,8),(9,4),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x1400000100c000140c0004000,0x1560,2,0x203cf0223055c18⟩
private theorem c53 : r53.HasChecks := ⟨[(1,4),(3,0),(3,1),(3,8),(4,0),(5,8),(5,9),(6,8),(9,4),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x1400000100c00024000002018,0x6105,2,0x881140ccc0c5611⟩
private theorem c54 : r54.HasChecks := ⟨[(0,3),(0,4),(1,3),(3,8),(4,1),(5,8),(5,9),(6,8),(9,4),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x1400000100c000240c0000010,0x561,2,0x203cf0063055c03⟩
private theorem c55 : r55.HasChecks := ⟨[(0,4),(3,0),(3,1),(3,8),(4,1),(5,8),(5,9),(6,8),(9,4),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x1400001080a00010000005004,0x1560,2,0x203cc2220655118⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(1,2),(1,4),(4,0),(5,7),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x1400001080a00010000304000,0x1560,1,0x20a5d198c194c5c1840d198⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,1),(4,0),(5,7),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1400001080a00020000001014,0x1605,2,0x40e1052c8882159⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,4),(1,2),(4,1),(5,7),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x1400001080a00020000300010,0x561,1,0x20a5d183c194c519840d183⟩
private theorem c59 : r59.HasChecks := ⟨[(0,4),(2,0),(2,1),(4,1),(5,7),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x1400001080e0000400000301c,0x6814,0,0xb7281b399170903⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x1400001080e0000400000700c,0x6804,0,0xb7281bc59170918⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x1400001080e000040c0300010,0x8164,0,0xc91a0bb5d40890d⟩
private theorem c62 : r62.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x1400001080e000040c0304000,0x8064,0,0xc91a0bb5d408929⟩
private theorem c63 : r63.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x1400001080e0001400000300c,0x6814,0,0xb5a21d259170902⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1400001080e0001400000500c,0x6831,0,0x162689189172046⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1400001080e0001400000600c,0x6821,0,0x162689189d62803⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x1400001080e00014000007004,0x6830,0,0xb62789809173070⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1400001080e00014000007008,0x6820,0,0xb62789809d65818⟩
private theorem c68 : r68.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x1400001080e00014040304000,0x6831,0,0x16264d0895420c4⟩
private theorem c69 : r69.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x1400001080e00014080304000,0x6830,0,0xb5a38d409543188⟩
private theorem c70 : r70.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x1400001080e000140c0104000,0x1682,0,0x2758c050067262c⟩
private theorem c71 : r71.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1400001080e000140c0204000,0x682,0,0x275940280671625⟩
private theorem c72 : r72.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1400001080e000140c0300000,0x8461,0,0x89116b0352216c5⟩
private theorem c73 : r73.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1400001080e0002400000101c,0x6831,0,0xb62789109173046⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x1400001080e0002400000201c,0x6821,0,0xb62789109d65803⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x1400001080e0002400000300c,0x6804,0,0xb5a21d259170910⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x1400001080e00024000003014,0x6830,0,0x162689c09172070⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x1400001080e00024000003018,0x6820,0,0x162689c09d62818⟩
private theorem c78 : r78.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x1400001080e00024040300010,0x6831,0,0xb5a38d089543181⟩
private theorem c79 : r79.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x1400001080e00024080300010,0x6830,0,0x16264d4095420e0⟩
private theorem c80 : r80.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1400001080e000240c0100010,0x1682,0,0x27594044067162c⟩
private theorem c81 : r81.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x1400001080e000240c0200010,0x682,0,0x2758c0880672625⟩
private theorem c82 : r82.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x1400001080e000240c0300000,0x8460,0,0x89116b0352216e8⟩
private theorem c83 : r83.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(5,9),(6,7),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1400001100e0000400000301c,0x7164,0,0xc91a06b6ca1848d⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x1400001100e0000400000700c,0x7064,0,0xc91a06b6ca184a9⟩
private theorem c85 : r85.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x1400001100e000040c0300010,0x6714,0,0xaea2362d83706c5⟩
private theorem c86 : r86.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x1400001100e000040c0304000,0x6704,0,0xaea2366583706e8⟩
private theorem c87 : r87.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x1400001100e0001400000300c,0x6174,0,0xb8a812a58170689⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x1400001100e0001400000500c,0x7136,0,0x69020eb31a2308d⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x1400001100e0001400000600c,0x1276,0,0xa489a54d9030c6c⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x1400001100e00014000007004,0x3670,0,0x38d8d223206ba88⟩
private theorem c91 : r91.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x1400001100e00014000007008,0x2706,0,0xb28612a59235958⟩
private theorem c92 : r92.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x1400001100e00014040304000,0x6713,0,0x12a68030a3420c4⟩
private theorem c93 : r93.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x1400001100e00014080304000,0x6703,0,0x12a70044a343150⟩
private theorem c94 : r94.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x1400001100e000140c0104000,0x6271,0,0x38a8ad188172c43⟩
private theorem c95 : r95.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(5,9),(6,8),(7,2),(9,4),(9,6)],by decide +kernel⟩

def block25 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block25 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block25_checked (r : Entry) (h : r ∈ block25) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
