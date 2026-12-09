module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 19 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0xc0281820000002000800300c,0x8640,0,0xc8d66441dc40488⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r1 : Entry := ⟨0xc02818200000020008003014,0x6380,0,0x84aa6c600762260⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r2 : Entry := ⟨0xc02818200000020008003018,0x2860,0,0x561d12211c1c548⟩
private theorem c2 : r2.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r3 : Entry := ⟨0xc02818200000020048300010,0x3861,0,0x561d93111c1eb42⟩
private theorem c3 : r3.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0xc02818200000020088300010,0x386,0,0x2706ed088a1225d⟩
private theorem c4 : r4.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0xc028182000000200c8100010,0x6821,0,0x76a1710d135e604⟩
private theorem c5 : r5.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0xc028182000000200c8200010,0x6820,0,0xd6a071601351a10⟩
private theorem c6 : r6.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0xc028182000000200c8300000,0x8640,0,0x9d87662d050d88⟩
private theorem c7 : r7.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0xc0401920000000400000301c,0x8514,0,0x6a6a2d2f5088246⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r9 : Entry := ⟨0xc0401920000000400000700c,0x8504,0,0x6a6a2d675088270⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r10 : Entry := ⟨0xc040192000000040c0300010,0x5184,0,0xa4b423b58868d8b⟩
private theorem c10 : r10.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r11 : Entry := ⟨0xc040192000000040c0304000,0x5084,0,0xa4b423b58868d99⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r12 : Entry := ⟨0xc0401920000001400000300c,0x4851,0,0x166289119a85880⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r13 : Entry := ⟨0xc0401920000001400000500c,0x1835,0,0xd6a0ce529cc202e⟩
private theorem c13 : r13.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r14 : Entry := ⟨0xc0401920000001400000600c,0x8521,0,0x2a6a89125c09803⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r15 : Entry := ⟨0xc04019200000014000007004,0x835,0,0x76a14e899a8401d⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r16 : Entry := ⟨0xc04019200000014000007008,0x8520,0,0x2a6ac9c25c0d818⟩
private theorem c16 : r16.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r17 : Entry := ⟨0xc04019200000014040304000,0x5831,0,0x16e44e0e12a9142⟩
private theorem c17 : r17.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r18 : Entry := ⟨0xc04019200000014080304000,0x5830,0,0x36854e6192ad0e0⟩
private theorem c18 : r18.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r19 : Entry := ⟨0xc040192000000140c0104000,0x2158,0,0xc0421ab30703d48⟩
private theorem c19 : r19.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r20 : Entry := ⟨0xc040192000000140c0204000,0x8520,0,0x2a6ae9425c0d620⟩
private theorem c20 : r20.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r21 : Entry := ⟨0xc040192000000140c0300000,0x8154,0,0xc84209a9da80809⟩
private theorem c21 : r21.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r22 : Entry := ⟨0xc0401920000002400000101c,0x1835,0,0x76a14e519a8402b⟩
private theorem c22 : r22.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0xc0401920000002400000201c,0x8521,0,0x2a6ac91a5c0d803⟩
private theorem c23 : r23.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0xc0401920000002400000300c,0x4850,0,0x166289819a85880⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0xc04019200000024000003014,0x835,0,0xd6a0ce8a9cc2035⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0xc04019200000024000003018,0x8520,0,0x2a6a89825c09818⟩
private theorem c26 : r26.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0xc04019200000024040300010,0x5831,0,0x36854e0d92ad0c4⟩
private theorem c27 : r27.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0xc04019200000024080300010,0x5830,0,0x16e44e6212a9150⟩
private theorem c28 : r28.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0xc040192000000240c0100010,0x8521,0,0x2a6ae90a5c0d604⟩
private theorem c29 : r29.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0xc040192000000240c0200010,0x2058,0,0xc0421a970703d41⟩
private theorem c30 : r30.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0xc040192000000240c0300000,0x8054,0,0xc8420955da80809⟩
private theorem c31 : r31.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0xc0481820000000000800301c,0x5184,0,0xa4b410b5886848d⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r33 : Entry := ⟨0xc0481820000000000800700c,0x5084,0,0xa4b410b588684a9⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r34 : Entry := ⟨0xc048182000000000c8300010,0x5184,0,0xa4b41cb582a890d⟩
private theorem c34 : r34.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r35 : Entry := ⟨0xc048182000000000c8304000,0x5084,0,0xa4b41cb582a8929⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r36 : Entry := ⟨0xc0481820000001000800300c,0x8154,0,0xc84236a9da804c9⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r37 : Entry := ⟨0xc0481820000001000800500c,0x5381,0,0x4b46c0c872a244⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r38 : Entry := ⟨0xc0481820000001000800600c,0x8512,0,0x2a6a98385989405⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r39 : Entry := ⟨0xc04818200000010008007004,0x3850,0,0x970392a19a85a60⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r40 : Entry := ⟨0xc04818200000010008007008,0x2508,0,0x621a12a7010b548⟩
private theorem c40 : r40.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r41 : Entry := ⟨0xc04818200000010048304000,0x1385,0,0xa731ad418a8026a⟩
private theorem c41 : r41.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r42 : Entry := ⟨0xc04818200000010088304000,0x385,0,0xa7302dc98a84255⟩
private theorem c42 : r42.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r43 : Entry := ⟨0xc048182000000100c8104000,0x5821,0,0x16e4710e12a9a02⟩
private theorem c43 : r43.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r44 : Entry := ⟨0xc048182000000100c8204000,0x5820,0,0x3685716192ad620⟩
private theorem c44 : r44.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r45 : Entry := ⟨0xc048182000000100c8300000,0x8541,0,0x88ba760f5088d81⟩
private theorem c45 : r45.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r46 : Entry := ⟨0xc0481820000002000800101c,0x3851,0,0x970392159a85a44⟩
private theorem c46 : r46.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r47 : Entry := ⟨0xc0481820000002000800201c,0x2518,0,0x621a1237010b541⟩
private theorem c47 : r47.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r48 : Entry := ⟨0xc0481820000002000800300c,0x8054,0,0xc8423655da804c9⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0xc04818200000020008003014,0x5380,0,0x4b46c60872a260⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0xc04818200000020008003018,0x8502,0,0x2a6a98c45989428⟩
private theorem c50 : r50.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0xc04818200000020048300010,0x1385,0,0xa7302d598a8426a⟩
private theorem c51 : r51.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0xc04818200000020088300010,0x385,0,0xa731ad098a80255⟩
private theorem c52 : r52.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0xc048182000000200c8100010,0x5821,0,0x3685710d92ad604⟩
private theorem c53 : r53.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0xc048182000000200c8200010,0x5820,0,0x16e4716212a9a10⟩
private theorem c54 : r54.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0xc048182000000200c8300000,0x8540,0,0x88ba76635088d88⟩
private theorem c55 : r55.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0xc06000200000014000006008,0x1605,1,0x2e0c0a19742018c5e045818⟩
private theorem c56 : r56.HasChecks := ⟨[(0,3),(1,3),(1,4),(3,8),(4,0),(6,9),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0xc060002000000140c0004000,0x6105,0,0x742020a73143c08⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(3,0),(3,1),(3,8),(4,0),(6,9),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0xc06000200000024000002018,0x1605,1,0x2e0c2a19742158c6e042818⟩
private theorem c58 : r58.HasChecks := ⟨[(0,3),(0,4),(1,3),(3,8),(4,1),(6,9),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0xc060002000000240c0000010,0x6015,0,0x742020373143c01⟩
private theorem c59 : r59.HasChecks := ⟨[(0,4),(3,0),(3,1),(3,8),(4,1),(6,9),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0xc0600920000000400000301c,0x6174,0,0x64aa02b7414848d⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0xc0600920000000400000700c,0x6074,0,0x64aa02b741484a9⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0xc060092000000040c0300010,0x7614,0,0xc556243a8a50d83⟩
private theorem c62 : r62.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0xc060092000000040c0304000,0x7604,0,0xc55624c68a50d98⟩
private theorem c63 : r63.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0xc0600920000001400000300c,0x7641,0,0xc5566409ea40481⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0xc0600920000001400000500c,0x3761,0,0x529d1205621ca81⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0xc0600920000001400000600c,0x6271,0,0xc4a6650c3162244⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0xc06009200000014000007004,0x3760,0,0x529cd220e21ba88⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0xc06009200000014000007008,0x6270,0,0x64ab65613166260⟩
private theorem c68 : r68.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0xc06009200000014040304000,0x6731,0,0xd6a04e0c1351142⟩
private theorem c69 : r69.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0xc06009200000014080304000,0x6730,0,0x76a14e61135e0e0⟩
private theorem c70 : r70.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0xc060092000000140c0104000,0x1276,0,0x3886ed40d01226b⟩
private theorem c71 : r71.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0xc060092000000140c0204000,0x2760,0,0x529d9a81621eb50⟩
private theorem c72 : r72.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0xc060092000000140c0300000,0x7641,0,0xd58760e8a50d81⟩
private theorem c73 : r73.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0xc0600920000002400000101c,0x3761,0,0x529cd204e21ba81⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0xc0600920000002400000201c,0x6271,0,0x64ab650d3166244⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0xc0600920000002400000300c,0x7640,0,0xc5566441ea40488⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0xc06009200000024000003014,0x3760,0,0x529d1221621ca88⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0xc06009200000024000003018,0x6270,0,0xc4a665603162260⟩
private theorem c78 : r78.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0xc06009200000024040300010,0x6731,0,0x76a14e0d135e0c4⟩
private theorem c79 : r79.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0xc06009200000024080300010,0x6730,0,0xd6a04e601351150⟩
private theorem c80 : r80.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0xc060092000000240c0100010,0x2761,0,0x529d9a11621eb42⟩
private theorem c81 : r81.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0xc060092000000240c0200010,0x276,0,0x3886ed08d01225d⟩
private theorem c82 : r82.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r83 : Entry := ⟨0xc060092000000240c0300000,0x7640,0,0xd5876628a50d88⟩
private theorem c83 : r83.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r84 : Entry := ⟨0xc0601120000000400000301c,0x5174,0,0xa4b402b5c06848d⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r85 : Entry := ⟨0xc0601120000000400000700c,0x5074,0,0xa4b402b5c0684a9⟩
private theorem c85 : r85.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r86 : Entry := ⟨0xc060112000000040c0300010,0x5174,0,0xa4b423b590a890d⟩
private theorem c86 : r86.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r87 : Entry := ⟨0xc060112000000040c0304000,0x5074,0,0xa4b423b590a8929⟩
private theorem c87 : r87.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r88 : Entry := ⟨0xc0601120000001400000300c,0x7154,0,0xc14236a9da80689⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r89 : Entry := ⟨0xc0601120000001400000500c,0x7513,0,0x316a83384b89085⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r90 : Entry := ⟨0xc0601120000001400000600c,0x5271,0,0x4b4650cb12a244⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r91 : Entry := ⟨0xc06011200000014000007004,0x3507,0,0x701a12a7010ba88⟩
private theorem c91 : r91.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r92 : Entry := ⟨0xc06011200000014000007008,0x2750,0,0x9a8392a1d285360⟩
private theorem c92 : r92.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r93 : Entry := ⟨0xc06011200000014040304000,0x5731,0,0x16e44e0e12a9142⟩
private theorem c93 : r93.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r94 : Entry := ⟨0xc06011200000014080304000,0x5730,0,0x36854e6192ad0e0⟩
private theorem c94 : r94.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r95 : Entry := ⟨0xc060112000000140c0104000,0x1275,0,0xb8b1ad41d08026a⟩
private theorem c95 : r95.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,6),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩

def block18 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block18 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block18_checked (r : Entry) (h : r ∈ block18) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
