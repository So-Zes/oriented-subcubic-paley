module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 12 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x80080018060201000800300c,0x6941,0,0xaf2464088d68902⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r1 : Entry := ⟨0x80080018060201000800500c,0x6931,0,0xb1a50918ed54085⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r2 : Entry := ⟨0x80080018060201000800600c,0x6921,0,0xb1a50918856c206⟩
private theorem c2 : r2.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r3 : Entry := ⟨0x800800180602010008007004,0x6930,0,0xb1a4c9c0ed560a8⟩
private theorem c3 : r3.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0x800800180602010008007008,0x6920,0,0xb1a4c9c0856e428⟩
private theorem c4 : r4.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0x800800180602010048304000,0x6913,0,0xae24c030e16c181⟩
private theorem c5 : r5.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0x800800180602010088304000,0x6903,0,0xae250044e16e0e0⟩
private theorem c6 : r6.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0x8008001806020100c8104000,0x6912,0,0xae24c030a56cc01⟩
private theorem c7 : r7.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0x8008001806020100c8204000,0x6902,0,0xae250044e56e620⟩
private theorem c8 : r8.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r9 : Entry := ⟨0x8008001806020100c8300000,0x6941,0,0xaf246d08a168d81⟩
private theorem c9 : r9.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r10 : Entry := ⟨0x80080018060202000800101c,0x6931,0,0xb1a4c918ed56085⟩
private theorem c10 : r10.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r11 : Entry := ⟨0x80080018060202000800201c,0x6921,0,0xb1a4c918856e405⟩
private theorem c11 : r11.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r12 : Entry := ⟨0x80080018060202000800300c,0x6940,0,0xaf2464408d68910⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r13 : Entry := ⟨0x800800180602020008003014,0x6930,0,0xb1a509c0ed540a8⟩
private theorem c13 : r13.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r14 : Entry := ⟨0x800800180602020008003018,0x6920,0,0xb1a509c0856c230⟩
private theorem c14 : r14.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r15 : Entry := ⟨0x800800180602020048300010,0x6913,0,0xae250028e16e0c4⟩
private theorem c15 : r15.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r16 : Entry := ⟨0x800800180602020088300010,0x6903,0,0xae24c084e16c188⟩
private theorem c16 : r16.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r17 : Entry := ⟨0x8008001806020200c8100010,0x6912,0,0xae250028a56e604⟩
private theorem c17 : r17.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r18 : Entry := ⟨0x8008001806020200c8200010,0x6902,0,0xae24c084a56cc08⟩
private theorem c18 : r18.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r19 : Entry := ⟨0x8008001806020200c8300000,0x6940,0,0xaf246d40a168d88⟩
private theorem c19 : r19.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(8,3),(9,5)],by decide +kernel⟩
private def r20 : Entry := ⟨0x80080028060200000800301c,0x6814,0,0x95a212351d60485⟩
private theorem c20 : r20.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r21 : Entry := ⟨0x80080028060200000800700c,0x6804,0,0x95a212a51d604a8⟩
private theorem c21 : r21.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r22 : Entry := ⟨0x8008002806020000c8300010,0x6814,0,0x95a2362d11706c5⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0x8008002806020000c8304000,0x6804,0,0x95a2366511706e8⟩
private theorem c23 : r23.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0x80080028060201000800300c,0x6841,0,0x772852151d60481⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0x80080028060201000800500c,0x3816,0,0x560752211231b03⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0x80080028060201000800600c,0x2681,0,0x475852158469943⟩
private theorem c26 : r26.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0x800800280602010008007004,0x3806,0,0x360612a51235b18⟩
private theorem c27 : r27.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0x800800280602010008007008,0x2680,0,0x758d221846e360⟩
private theorem c28 : r28.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0x800800280602010048304000,0x6381,0,0x67286d090159383⟩
private theorem c29 : r29.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0x800800280602010088304000,0x6380,0,0x6729ad410175398⟩
private theorem c30 : r30.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0x8008002806020100c8104000,0x6812,0,0xd62680331542604⟩
private theorem c31 : r31.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0x8008002806020100c8204000,0x6802,0,0xd62700471545620⟩
private theorem c32 : r32.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r33 : Entry := ⟨0x8008002806020100c8300000,0x6814,0,0x95a2062511706c4⟩
private theorem c33 : r33.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r34 : Entry := ⟨0x80080028060202000800101c,0x3816,0,0x360612351235b03⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r35 : Entry := ⟨0x80080028060202000800201c,0x2681,0,0x758d205846e344⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r36 : Entry := ⟨0x80080028060202000800300c,0x6840,0,0x772852a11d60488⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r37 : Entry := ⟨0x800800280602020008003014,0x3806,0,0x560752051231b18⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r38 : Entry := ⟨0x800800280602020008003018,0x2680,0,0x475852a18469958⟩
private theorem c38 : r38.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r39 : Entry := ⟨0x800800280602020048300010,0x6381,0,0x6729ad090175383⟩
private theorem c39 : r39.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r40 : Entry := ⟨0x800800280602020088300010,0x6380,0,0x67286d4101592e8⟩
private theorem c40 : r40.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r41 : Entry := ⟨0x8008002806020200c8100010,0x6812,0,0xd627002b1545604⟩
private theorem c41 : r41.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r42 : Entry := ⟨0x8008002806020200c8200010,0x6802,0,0xd62680871542620⟩
private theorem c42 : r42.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r43 : Entry := ⟨0x8008002806020200c8300000,0x6804,0,0x95a2062511706e0⟩
private theorem c43 : r43.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,7),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r44 : Entry := ⟨0x800800300402010000006008,0x1605,2,0x6460a82f4084a19⟩
private theorem c44 : r44.HasChecks := ⟨[(0,3),(1,3),(1,4),(4,0),(4,9),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r45 : Entry := ⟨0x8008003004020100c0004000,0x6150,1,0x50cdc180c62e842c0c3c08⟩
private theorem c45 : r45.HasChecks := ⟨[(1,4),(3,0),(3,1),(4,0),(4,9),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r46 : Entry := ⟨0x800800300402020000002018,0x1650,2,0x20671022308a818⟩
private theorem c46 : r46.HasChecks := ⟨[(0,3),(0,4),(1,3),(4,1),(4,9),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r47 : Entry := ⟨0x8008003004020200c0000010,0x5160,1,0x15059c184c1c6840c01cc08⟩
private theorem c47 : r47.HasChecks := ⟨[(0,4),(3,0),(3,1),(4,1),(4,9),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r48 : Entry := ⟨0x80080030060200000800301c,0x1674,0,0x40dc244d50581ad⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0x80080030060200000800700c,0x674,0,0x40dc246950581ad⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0x8008003006020000c8300010,0x4671,0,0xc8d09e01505dd81⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0x8008003006020000c8304000,0x4670,0,0xc8d09e01505dd98⟩
private theorem c51 : r51.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0x80080030060201000800300c,0x6714,0,0x8ea22b250370902⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0x80080030060201000800500c,0x6731,0,0x7aa889196361103⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0x80080030060201000800600c,0x6721,0,0x7aa889190371803⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0x800800300602010008007004,0x6730,0,0x7aa989806365118⟩
private theorem c55 : r55.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0x800800300602010008007008,0x6720,0,0x7aa989806363230⟩
private theorem c56 : r56.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0x800800300602010048304000,0x1673,0,0x18d8c05130700ec⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0x800800300602010088304000,0x673,0,0x18d9402930710e5⟩
private theorem c58 : r58.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0x8008003006020100c8104000,0x6721,0,0x7aa859172342604⟩
private theorem c59 : r59.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0x8008003006020100c8204000,0x6720,0,0x7aa999a06365620⟩
private theorem c60 : r60.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0x8008003006020100c8300000,0x4671,0,0xc8d0b60d505dd80⟩
private theorem c61 : r61.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0x80080030060202000800101c,0x6731,0,0x7aa989106365103⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0x80080030060202000800201c,0x6721,0,0x7aa989106363206⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0x80080030060202000800300c,0x6704,0,0x8ea22b250370910⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0x800800300602020008003014,0x6730,0,0x7aa889c16361118⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0x800800300602020008003018,0x6720,0,0x7aa889c10371818⟩
private theorem c66 : r66.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0x800800300602020048300010,0x1673,0,0x18d9404530710ec⟩
private theorem c67 : r67.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0x800800300602020088300010,0x673,0,0x18d8c08930700e5⟩
private theorem c68 : r68.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0x8008003006020200c8100010,0x6721,0,0x7aa999146365604⟩
private theorem c69 : r69.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0x8008003006020200c8200010,0x6720,0,0x7aa859a32342620⟩
private theorem c70 : r70.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0x8008003006020200c8300000,0x4670,0,0xc8d0b661505dd80⟩
private theorem c71 : r71.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(5,8),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0x80080038020200000800301c,0x5814,0,0x374412349d28485⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0x80080038020200000800700c,0x5804,0,0x374412a49d284a8⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0x8008003802020000c8300010,0x1584,0,0x246a2d5a0ac826b⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0x8008003802020000c8304000,0x584,0,0x246a2dca0ac825d⟩
private theorem c75 : r75.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0x80080038020201000800300c,0x5841,0,0xb59452149d28481⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0x80080038020201000800500c,0x3815,0,0xb630d2359381b03⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0x80080038020201000800600c,0x2581,0,0x274b1207054c541⟩
private theorem c78 : r78.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0x800800380202010008007004,0x3805,0,0xb63112071305b18⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0x800800380202010008007008,0x2580,0,0x274b92a0054b548⟩
private theorem c80 : r80.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0x800800380202010048304000,0x5381,0,0xa7446d0881ac2c5⟩
private theorem c81 : r81.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0x800800380202010088304000,0x5380,0,0x2745ad4081ae2e8⟩
private theorem c82 : r82.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r83 : Entry := ⟨0x8008003802020100c8104000,0x5812,0,0x1634c032142a604⟩
private theorem c83 : r83.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r84 : Entry := ⟨0x8008003802020100c8204000,0x5802,0,0x16358044942e620⟩
private theorem c84 : r84.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r85 : Entry := ⟨0x8008003802020100c8300000,0x5841,0,0xb594760c91a86c4⟩
private theorem c85 : r85.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r86 : Entry := ⟨0x80080038020202000800101c,0x3815,0,0xb63112231305b03⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r87 : Entry := ⟨0x80080038020202000800201c,0x2581,0,0x274b9214054b541⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r88 : Entry := ⟨0x80080038020202000800300c,0x5840,0,0xb59452a09d28488⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r89 : Entry := ⟨0x800800380202020008003014,0x3805,0,0xb630d2a59381b18⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r90 : Entry := ⟨0x800800380202020008003018,0x2580,0,0x274b1223054c548⟩
private theorem c90 : r90.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r91 : Entry := ⟨0x800800380202020048300010,0x5381,0,0x2745ad0881ae2c5⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r92 : Entry := ⟨0x800800380202020088300010,0x5380,0,0xa7446d4081ac2e8⟩
private theorem c92 : r92.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r93 : Entry := ⟨0x8008003802020200c8100010,0x5812,0,0x16358028942e604⟩
private theorem c93 : r93.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r94 : Entry := ⟨0x8008003802020200c8200010,0x5802,0,0x1634c086142a620⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r95 : Entry := ⟨0x8008003802020200c8300000,0x5840,0,0xb594766091a86e0⟩
private theorem c95 : r95.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,7),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩

def block11 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block11 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block11_checked (r : Entry) (h : r ∈ block11) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
