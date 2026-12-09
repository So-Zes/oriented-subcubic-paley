module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 31 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x1406019000000024080300010,0x5903,0,0xa6a4808492aa0e0⟩
private theorem c0 : r0.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x14060190000000240c0100010,0x5912,0,0xa6a58030976bc01⟩
private theorem c1 : r1.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x14060190000000240c0200010,0x5902,0,0xa6a48084c76a620⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x14060190000000240c0300000,0x4905,0,0xae80b664b745d40⟩
private theorem c3 : r3.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x1406800000800010000006008,0x6105,2,0x981040cd60c4611⟩
private theorem c4 : r4.HasChecks := ⟨[(0,3),(1,3),(1,4),(4,0),(5,9),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x14068000008000100c0004000,0x1560,0,0xd01ae842e00e628⟩
private theorem c5 : r5.HasChecks := ⟨[(1,4),(3,0),(3,1),(4,0),(5,9),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x1406800000800020000002018,0x6105,2,0x981140cce0c5611⟩
private theorem c6 : r6.HasChecks := ⟨[(0,3),(0,4),(1,3),(4,1),(5,9),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x14068000008000200c0000010,0x1560,0,0x101a6841e00c628⟩
private theorem c7 : r7.HasChecks := ⟨[(0,4),(3,0),(3,1),(4,1),(5,9),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x140680800080000000800301c,0x7614,0,0x715c2d2f0a50246⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x140680800080000000800700c,0x7604,0,0x715c2d670a50270⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x14068080008000000c8300010,0x6174,0,0xa4a61cb5c148d8b⟩
private theorem c10 : r10.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x14068080008000000c8304000,0x6074,0,0xa4a61cb5c148d99⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x140680800080001000800300c,0x4761,0,0x129c8911d215500⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x140680800080001000800500c,0x7631,0,0x315c89126a41103⟩
private theorem c13 : r13.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x140680800080001000800600c,0x1726,0,0xd684f152e21a02e⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x1406808000800010008007004,0x7630,0,0x315cc9c26a45118⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x1406808000800010008007008,0x726,0,0x76857189d21401d⟩
private theorem c16 : r16.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x1406808000800010048304000,0x3167,0,0xc01813b33023b88⟩
private theorem c17 : r17.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x1406808000800010088304000,0x7630,0,0x315ccd426a450e0⟩
private theorem c18 : r18.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x14068080008000100c8104000,0x6721,0,0x16ac710e1351a02⟩
private theorem c19 : r19.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x14068080008000100c8204000,0x6720,0,0x36a171621355620⟩
private theorem c20 : r20.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x14068080008000100c8300000,0x7164,0,0xc11809a9da10109⟩
private theorem c21 : r21.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x140680800080002000800101c,0x7631,0,0x315cc91a6a45103⟩
private theorem c22 : r22.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x140680800080002000800201c,0x1726,0,0x76857151d21402b⟩
private theorem c23 : r23.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x140680800080002000800300c,0x4760,0,0x129c8981d215500⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x1406808000800020008003014,0x7630,0,0x315c89826a41118⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x1406808000800020008003018,0x726,0,0xd684f18ae21a035⟩
private theorem c26 : r26.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x1406808000800020048300010,0x7631,0,0x315ccd0a6a450c4⟩
private theorem c27 : r27.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x1406808000800020088300010,0x3067,0,0xc01813973023b81⟩
private theorem c28 : r28.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x14068080008000200c8100010,0x6721,0,0x36a1710e1355604⟩
private theorem c29 : r29.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x14068080008000200c8200010,0x6720,0,0x16ac71621351a10⟩
private theorem c30 : r30.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x14068080008000200c8300000,0x7064,0,0xc1180955da10109⟩
private theorem c31 : r31.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x140681000080000000800301c,0x7514,0,0xc53a2d2dea08246⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x140681000080000000800700c,0x7504,0,0xc53a2d65ea08270⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x14068100008000000c8300010,0x5174,0,0x64d41cb74068d8b⟩
private theorem c34 : r34.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x14068100008000000c8304000,0x5074,0,0x64d41cb74068d99⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x140681000080001000800300c,0x4751,0,0xa2a28910b345900⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x140681000080001000800500c,0x7531,0,0x516b0919ea0c046⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x140681000080001000800600c,0x1725,0,0x36a0f150b34202b⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x1406810000800010008007004,0x7530,0,0x516ac9c1ea0d118⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x1406810000800010008007008,0x725,0,0x36a17188b343035⟩
private theorem c40 : r40.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x1406810000800010048304000,0x7513,0,0xd4a8032ea0a0c4⟩
private theorem c41 : r41.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x1406810000800010088304000,0x7503,0,0xd4b0045ea0d0e0⟩
private theorem c42 : r42.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x14068100008000100c8104000,0x5721,0,0xd684710c12a9a02⟩
private theorem c43 : r43.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x14068100008000100c8204000,0x5720,0,0x7685716112ee620⟩
private theorem c44 : r44.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x14068100008000100c8300000,0x7541,0,0xd4a6d09ea086c4⟩
private theorem c45 : r45.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x140681000080002000800101c,0x7531,0,0x516ac919ea0d103⟩
private theorem c46 : r46.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x140681000080002000800201c,0x1725,0,0x36a17150b34302e⟩
private theorem c47 : r47.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x140681000080002000800300c,0x4750,0,0xa2a28980b345900⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x1406810000800020008003014,0x7530,0,0x516b09c1ea0c070⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x1406810000800020008003018,0x725,0,0x36a0f188b34201d⟩
private theorem c50 : r50.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x1406810000800020048300010,0x7513,0,0xd4b0029ea0d0c4⟩
private theorem c51 : r51.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x1406810000800020088300010,0x7503,0,0xd4a8086ea0a0e0⟩
private theorem c52 : r52.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x14068100008000200c8100010,0x5721,0,0x7685710d12ee604⟩
private theorem c53 : r53.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x14068100008000200c8200010,0x5720,0,0xd684716012a9a10⟩
private theorem c54 : r54.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x14068100008000200c8300000,0x7540,0,0xd4a6d41ea086e0⟩
private theorem c55 : r55.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x140681800000000000800301c,0x5491,0,0x20a5640c12a9500⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x140681800000000000800700c,0x5490,0,0x20a5646012a9500⟩
private theorem c57 : r57.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x14068180000000000c8300010,0x5491,0,0x3425760412a9780⟩
private theorem c58 : r58.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x14068180000000000c8304000,0x5490,0,0x3425762012a9780⟩
private theorem c59 : r59.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x140681800000001000800300c,0x4915,0,0xba809b38b745840⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x140681800000001000800500c,0x5931,0,0xa2a48910b36a103⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x140681800000001000800600c,0x5921,0,0xa2a48910b36a803⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x1406818000000010008007004,0x5930,0,0xa2a58980b36d118⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x1406818000000010008007008,0x5920,0,0xa2a58980c36b230⟩
private theorem c64 : r64.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1406818000000010048304000,0x5913,0,0xb4a48030b96a0c4⟩
private theorem c65 : r65.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1406818000000010088304000,0x5903,0,0xb4a58044b36b188⟩
private theorem c66 : r66.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x14068180000000100c8104000,0x5912,0,0xb4a4803092aa604⟩
private theorem c67 : r67.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x14068180000000100c8204000,0x5902,0,0xb4a5804492aba10⟩
private theorem c68 : r68.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x14068180000000100c8300000,0x4915,0,0xb580b62cb745b80⟩
private theorem c69 : r69.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x140681800000002000800101c,0x5931,0,0xa2a58910b36d103⟩
private theorem c70 : r70.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x140681800000002000800201c,0x5921,0,0xa2a58910c36b206⟩
private theorem c71 : r71.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x140681800000002000800300c,0x4905,0,0xba809bc4b745840⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1406818000000020008003014,0x5930,0,0xa2a48980b36a118⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1406818000000020008003018,0x5920,0,0xa2a48980b36a818⟩
private theorem c74 : r74.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x1406818000000020048300010,0x5913,0,0xb4a58030b36b181⟩
private theorem c75 : r75.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x1406818000000020088300010,0x5903,0,0xb4a48084b96a0e0⟩
private theorem c76 : r76.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x14068180000000200c8100010,0x5912,0,0xb4a5803092aba02⟩
private theorem c77 : r77.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x14068180000000200c8200010,0x5902,0,0xb4a4808492aa620⟩
private theorem c78 : r78.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x14068180000000200c8300000,0x4905,0,0xb580b664b745b80⟩
private theorem c79 : r79.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,6)],by decide +kernel⟩

def block30 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79]

private theorem checked : allChecked block30 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,True.intro⟩

theorem block30_checked (r : Entry) (h : r ∈ block30) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
