module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 29 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x1400800180c0000000800301c,0x5714,0,0x7ac41b3b2228903⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x1400800180c0000000800700c,0x5704,0,0x7ac41bc72228918⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x1400800180c000000c8300010,0x5714,0,0xce9424372228d83⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x1400800180c000000c8304000,0x5704,0,0xce9424a72228d98⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x1400800180c0001000800300c,0x5741,0,0x8e94640b2228902⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x1400800180c0001000800500c,0x5731,0,0x7ac509186329103⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x1400800180c0001000800600c,0x5721,0,0x7ac50918632a206⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x1400800180c00010008007004,0x7503,1,0x2565e0a97b4402a5378b070⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x1400800180c00010008007008,0x5720,0,0x7ac5498103ae428⟩
private theorem c8 : r8.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x1400800180c00010048304000,0x1573,0,0x18cb0046b1880ec⟩
private theorem c9 : r9.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x1400800180c00010088304000,0x3507,0,0x406b1665318bb50⟩
private theorem c10 : r10.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x1400800180c000100c8104000,0x5721,0,0x7ac51914632a604⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x1400800180c000100c8204000,0x5720,0,0xd2b4e943222bc08⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x1400800180c000100c8300000,0x7451,0,0x69035d022a416c5⟩
private theorem c13 : r13.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x1400800180c0002000800101c,0x7513,1,0x2565e08d7b440235378b046⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x1400800180c0002000800201c,0x5721,0,0x7ac5491103ae405⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x1400800180c0002000800300c,0x5740,0,0x8e9464432228910⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x1400800180c00020008003014,0x5730,0,0x7ac509c06329118⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x1400800180c00020008003018,0x5720,0,0x7ac509c0632a230⟩
private theorem c18 : r18.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x1400800180c00020048300010,0x3517,0,0x406b162d318bb42⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x1400800180c00020088300010,0x573,0,0x18cb002ab1880e5⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x1400800180c000200c8100010,0x5721,0,0xd2b4e90b222bc01⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x1400800180c000200c8200010,0x5720,0,0x7ac519a0632a620⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x1400800180c000200c8300000,0x7450,0,0x69035d022a416e8⟩
private theorem c23 : r23.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x140201900080000400000301c,0x8614,0,0x6a5c2d2f5050246⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x140201900080000400000700c,0x8604,0,0x6a5c2d675050270⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x14020190008000040c0300010,0x6184,0,0xa4a623b58948d8b⟩
private theorem c26 : r26.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x14020190008000040c0304000,0x6084,0,0xa4a623b58948d99⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x140201900080001400000300c,0x4861,0,0x161c89119a15880⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x140201900080001400000500c,0x1836,0,0xd684ce529c1a02e⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x140201900080001400000600c,0x8621,0,0x2a5c89125c41803⟩
private theorem c30 : r30.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x1402019000800014000007004,0x836,0,0x76854e899a1401d⟩
private theorem c31 : r31.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x1402019000800014000007008,0x8620,0,0x2a5cc9c25c45818⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x1402019000800014040304000,0x6831,0,0x16ac4e0e1351142⟩
private theorem c33 : r33.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x1402019000800014080304000,0x6830,0,0x36a14e6213550e0⟩
private theorem c34 : r34.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x14020190008000140c0104000,0x2168,0,0xc0181ab30623d48⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x14020190008000140c0204000,0x8620,0,0x2a5ce9425c45620⟩
private theorem c36 : r36.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x14020190008000140c0300000,0x8164,0,0xc81809a9da10809⟩
private theorem c37 : r37.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x140201900080002400000101c,0x1836,0,0x76854e519a1402b⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x140201900080002400000201c,0x8621,0,0x2a5cc91a5c45803⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x140201900080002400000300c,0x4860,0,0x161c89819a15880⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x1402019000800024000003014,0x836,0,0xd684ce8a9c1a035⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x1402019000800024000003018,0x8620,0,0x2a5c89825c41818⟩
private theorem c42 : r42.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x1402019000800024040300010,0x6831,0,0x36a14e0e13550c4⟩
private theorem c43 : r43.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x1402019000800024080300010,0x6830,0,0x16ac4e621351150⟩
private theorem c44 : r44.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x14020190008000240c0100010,0x8621,0,0x2a5ce90a5c45604⟩
private theorem c45 : r45.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x14020190008000240c0200010,0x2068,0,0xc0181a970623d41⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x14020190008000240c0300000,0x8064,0,0xc8180955da10809⟩
private theorem c47 : r47.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x140281800080000000800301c,0x6184,0,0xa4a610b5894848d⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x140281800080000000800700c,0x6084,0,0xa4a610b589484a9⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x14028180008000000c8300010,0x6184,0,0xa4a61cb5835090d⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x14028180008000000c8304000,0x6084,0,0xa4a61cb58350929⟩
private theorem c51 : r51.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x140281800080001000800300c,0x8164,0,0xc81836a9da104c9⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x140281800080001000800500c,0x6381,0,0x4a66c0c8762244⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x140281800080001000800600c,0x8612,0,0x2a5c98385871405⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x1402818000800010008007004,0x3860,0,0x971192a19a15a60⟩
private theorem c55 : r55.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x1402818000800010008007008,0x2608,0,0x625212a70063548⟩
private theorem c56 : r56.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x1402818000800010048304000,0x1386,0,0xa707ad418a1026a⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1402818000800010088304000,0x386,0,0xa7062dc98a14255⟩
private theorem c58 : r58.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x14028180008000100c8104000,0x6821,0,0x16ac710e1351a02⟩
private theorem c59 : r59.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x14028180008000100c8204000,0x6820,0,0x36a171621355620⟩
private theorem c60 : r60.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x14028180008000100c8300000,0x8641,0,0x88d6760f5050d81⟩
private theorem c61 : r61.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x140281800080002000800101c,0x3861,0,0x971192159a15a44⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x140281800080002000800201c,0x2618,0,0x625212370063541⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x140281800080002000800300c,0x8064,0,0xc8183655da104c9⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1402818000800020008003014,0x6380,0,0x4a66c608762260⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1402818000800020008003018,0x8602,0,0x2a5c98c45871428⟩
private theorem c66 : r66.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x1402818000800020048300010,0x1386,0,0xa7062d598a1426a⟩
private theorem c67 : r67.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1402818000800020088300010,0x386,0,0xa707ad098a10255⟩
private theorem c68 : r68.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x14028180008000200c8100010,0x6821,0,0x36a1710e1355604⟩
private theorem c69 : r69.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x14028180008000200c8200010,0x6820,0,0x16ac71621351a10⟩
private theorem c70 : r70.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x14028180008000200c8300000,0x8640,0,0x88d676635050d88⟩
private theorem c71 : r71.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x140401900080000400000301c,0x8514,0,0xc8ba2d2ddc08246⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x140401900080000400000700c,0x8504,0,0xc8ba2d65dc08270⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x14040190008000040c0300010,0x5184,0,0x64d423b70868d8b⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x14040190008000040c0304000,0x5084,0,0x64d423b70868d99⟩
private theorem c75 : r75.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x140401900080001400000300c,0x4851,0,0xb42289109745900⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x140401900080001400000500c,0x1835,0,0x36a0ce50974202b⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x140401900080001400000600c,0x8521,0,0x4a6b0919dc0c206⟩
private theorem c78 : r78.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x1404019000800014000007004,0x835,0,0x36a14e889743035⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x1404019000800014000007008,0x8520,0,0x4a6ac9c1dc0d818⟩
private theorem c80 : r80.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1404019000800014040304000,0x5831,0,0xd6844e0c12a9142⟩
private theorem c81 : r81.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x1404019000800014080304000,0x5830,0,0x76854e6112ee0e0⟩
private theorem c82 : r82.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x14040190008000140c0104000,0x8512,0,0x9ca8032dc0a604⟩
private theorem c83 : r83.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x14040190008000140c0204000,0x8502,0,0x9cb0045dc0d620⟩
private theorem c84 : r84.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x14040190008000140c0300000,0x8541,0,0x9ca6d09dc086c4⟩
private theorem c85 : r85.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x140401900080002400000101c,0x1835,0,0x36a14e50974302e⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x140401900080002400000201c,0x8521,0,0x4a6ac919dc0d803⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x140401900080002400000300c,0x4850,0,0xb42289809745900⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x1404019000800024000003014,0x835,0,0x36a0ce88974201d⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x1404019000800024000003018,0x8520,0,0x4a6b09c1dc0c230⟩
private theorem c90 : r90.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x1404019000800024040300010,0x5831,0,0x76854e0d12ee0c4⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x1404019000800024080300010,0x5830,0,0xd6844e6012a9150⟩
private theorem c92 : r92.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x14040190008000240c0100010,0x8512,0,0x9cb0029dc0d604⟩
private theorem c93 : r93.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x14040190008000240c0200010,0x8502,0,0x9ca8086dc0a620⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x14040190008000240c0300000,0x8540,0,0x9ca6d41dc086e0⟩
private theorem c95 : r95.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,6),(9,4),(9,6)],by decide +kernel⟩

def block28 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block28 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block28_checked (r : Entry) (h : r ∈ block28) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
