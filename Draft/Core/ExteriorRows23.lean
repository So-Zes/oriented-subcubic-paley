module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 24 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x1002019000802014000007008,0x8620,0,0x2a5d89825c43230⟩
private theorem c0 : r0.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x1002019000802014040304000,0x8316,0,0xc9896829da11383⟩
private theorem c1 : r1.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x1002019000802014080304000,0x6830,0,0x16ad4e621353150⟩
private theorem c2 : r2.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x10020190008020140c0104000,0x8621,0,0x6a5c690a5c42604⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x10020190008020140c0204000,0x2086,0,0x668462d68624d41⟩
private theorem c4 : r4.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x10020190008020140c0300000,0x8641,0,0x6a5c6d0a5c406c4⟩
private theorem c5 : r5.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x100201900080202400000101c,0x1836,0,0x76844e519a1102e⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x100201900080202400000201c,0x8621,0,0x2a5d89125c43206⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x100201900080202400000300c,0x4860,0,0x94148983162d900⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x1002019000802024000003014,0x3608,1,0x302d56d1a028f2a60052670⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x1002019000802024000003018,0x8620,0,0x2a5d09c25c42230⟩
private theorem c10 : r10.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x1002019000802024040300010,0x6831,0,0x16ad4e0e1353142⟩
private theorem c11 : r11.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x1002019000802024080300010,0x8306,0,0xc9896845da11398⟩
private theorem c12 : r12.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x10020190008020240c0100010,0x2186,0,0x668462ba8624d48⟩
private theorem c13 : r13.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x10020190008020240c0200010,0x8620,0,0x6a5c69425c42620⟩
private theorem c14 : r14.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x10020190008020240c0300000,0x8640,0,0x6a5c6d425c406e0⟩
private theorem c15 : r15.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,5),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x100281800080200000800301c,0x8614,0,0x2a5c1b3a5c40485⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x100281800080200000800700c,0x8604,0,0x2a5c1bc65c404a8⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x10028180008020000c8300010,0x8614,0,0x29d8362e5050d83⟩
private theorem c18 : r18.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x10028180008020000c8304000,0x8604,0,0x29d836665050d98⟩
private theorem c19 : r19.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x100281800080201000800300c,0x6481,0,0x4a754018949485⟩
private theorem c20 : r20.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x100281800080201000800500c,0x6381,0,0xa4a66c0c8764246⟩
private theorem c21 : r21.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x100281800080201000800600c,0x1286,0,0xa7071d458a16468⟩
private theorem c22 : r22.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x1002818000802010008007004,0x6380,0,0x4a76c608766260⟩
private theorem c23 : r23.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x1002818000802010008007008,0x2860,0,0x161cd2229c1b548⟩
private theorem c24 : r24.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x1002818000802010048304000,0x1386,0,0xa706ed418a1626b⟩
private theorem c25 : r25.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x1002818000802010088304000,0x386,0,0xa7066dcb062425d⟩
private theorem c26 : r26.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x10028180008020100c8104000,0x8216,0,0xab06f521da11c43⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x10028180008020100c8204000,0x6820,0,0x16ad71621353a10⟩
private theorem c28 : r28.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x10028180008020100c8300000,0x8641,0,0x6a5c5b165050d81⟩
private theorem c29 : r29.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x100281800080202000800101c,0x6381,0,0x4a76c0c8766244⟩
private theorem c30 : r30.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x100281800080202000800201c,0x2861,0,0x161cd2069c1b541⟩
private theorem c31 : r31.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x100281800080202000800300c,0x6480,0,0x4a7540189494a8⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x1002818000802020008003014,0x6380,0,0xa4a66c608764270⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x1002818000802020008003018,0x286,0,0xa7071d298a16445⟩
private theorem c34 : r34.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x1002818000802020048300010,0x1386,0,0xa7066d5b062426b⟩
private theorem c35 : r35.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x1002818000802020088300010,0x386,0,0xa706ed098a1625d⟩
private theorem c36 : r36.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x10028180008020200c8100010,0x6821,0,0x16ad710e1353a02⟩
private theorem c37 : r37.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x10028180008020200c8200010,0x8206,0,0xab06f505da11c58⟩
private theorem c38 : r38.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x10028180008020200c8300000,0x8640,0,0x6a5c5ba25050d88⟩
private theorem c39 : r39.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,5),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x100401900080200400000301c,0x8514,0,0x48ba2d2d5988246⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x100401900080200400000700c,0x8504,0,0x48ba2d655988270⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x10040190008020040c0300010,0x1854,0,0x5662094c974092d⟩
private theorem c42 : r42.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x10040190008020040c0304000,0x854,0,0x56620968974092d⟩
private theorem c43 : r43.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x100401900080201400000300c,0x4851,0,0x770289111cc5840⟩
private theorem c44 : r44.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x100401900080201400000500c,0x1835,0,0x96e0ce52174202e⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x100401900080201400000600c,0x5128,0,0x6044b1b0072d60e⟩
private theorem c46 : r46.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x1004019000802014000007004,0x835,0,0x56e04e88974401d⟩
private theorem c47 : r47.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x1004019000802014000007008,0x8520,0,0x4a6b4982dc0b230⟩
private theorem c48 : r48.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x1004019000802014040304000,0x5831,0,0x76844e0d12e9142⟩
private theorem c49 : r49.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x1004019000802014080304000,0x5830,0,0xd6854e6012ab150⟩
private theorem c50 : r50.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x10040190008020140c0104000,0x8512,0,0x9cac031dc0a604⟩
private theorem c51 : r51.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x10040190008020140c0204000,0x8502,0,0x9cb8045dc0e620⟩
private theorem c52 : r52.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x10040190008020140c0300000,0x5481,0,0xc4b573010729b42⟩
private theorem c53 : r53.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x100401900080202400000101c,0x1835,0,0x56e04e50974402b⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x100401900080202400000201c,0x8521,0,0x4a6b4912dc0b206⟩
private theorem c55 : r55.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x100401900080202400000300c,0x4850,0,0x770289811cc5840⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x1004019000802024000003014,0x835,0,0x96e0ce8a1742035⟩
private theorem c57 : r57.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1004019000802024000003018,0x5028,0,0x6044b194072d631⟩
private theorem c58 : r58.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x1004019000802024040300010,0x5831,0,0xd6854e0c12ab142⟩
private theorem c59 : r59.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x1004019000802024080300010,0x5830,0,0x76844e6112e9150⟩
private theorem c60 : r60.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x10040190008020240c0100010,0x8512,0,0x9cb8029dc0e604⟩
private theorem c61 : r61.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x10040190008020240c0200010,0x8502,0,0x9cac085dc0a620⟩
private theorem c62 : r62.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x10040190008020240c0300000,0x5480,0,0xc4b573010729b50⟩
private theorem c63 : r63.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(7,6),(8,6),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x100481800080200000800301c,0x8514,0,0x4a6a1b395988485⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x100481800080200000800700c,0x8504,0,0x4a6a1bc559884a8⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x10048180008020000c8300010,0x8451,0,0x48435b115b81cc0⟩
private theorem c66 : r66.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x10048180008020000c8304000,0x8450,0,0x48435b815b81cc0⟩
private theorem c67 : r67.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x100481800080201000800300c,0x8541,0,0x48ba64095988481⟩
private theorem c68 : r68.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x100481800080201000800500c,0x3851,0,0x566252149744a81⟩
private theorem c69 : r69.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x100481800080201000800600c,0x2851,0,0x566252149cc4541⟩
private theorem c70 : r70.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x1004818000802010008007004,0x5380,0,0xc4b56c60072e260⟩
private theorem c71 : r71.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1004818000802010008007008,0x2850,0,0x566352211cc5548⟩
private theorem c72 : r72.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1004818000802010048304000,0x1385,0,0x2731ad408a8026a⟩
private theorem c73 : r73.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1004818000802010088304000,0x385,0,0x27302dc88a84255⟩
private theorem c74 : r74.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x10048180008020100c8104000,0x5821,0,0x7684710d12e9a02⟩
private theorem c75 : r75.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x10048180008020100c8204000,0x5820,0,0xd685716012aba10⟩
private theorem c76 : r76.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x10048180008020100c8300000,0x8154,0,0x48421bb0da80109⟩
private theorem c77 : r77.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x100481800080202000800101c,0x5381,0,0xc4b56c0c072e244⟩
private theorem c78 : r78.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x100481800080202000800201c,0x2851,0,0x566352051cc5541⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x100481800080202000800300c,0x8540,0,0x48ba64415988488⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1004818000802020008003014,0x3850,0,0x566252a09744a88⟩
private theorem c81 : r81.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x1004818000802020008003018,0x2850,0,0x566252a09cc4548⟩
private theorem c82 : r82.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x1004818000802020048300010,0x1385,0,0x27302d588a8426a⟩
private theorem c83 : r83.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1004818000802020088300010,0x385,0,0x2731ad088a80255⟩
private theorem c84 : r84.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x10048180008020200c8100010,0x5821,0,0xd685710c12aba02⟩
private theorem c85 : r85.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x10048180008020200c8200010,0x5820,0,0x7684716112e9a10⟩
private theorem c86 : r86.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x10048180008020200c8300000,0x8054,0,0x48421b94da80109⟩
private theorem c87 : r87.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(7,6),(8,3),(8,6),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x1006000000802014000006008,0x5106,1,0x2e01ca19740d9846e01b408⟩
private theorem c88 : r88.HasChecks := ⟨[(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x10060000008020140c0004000,0x6105,0,0x342020a63143c08⟩
private theorem c89 : r89.HasChecks := ⟨[(1,4),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x1006000000802024000002018,0x5016,1,0x2e01ca0b740d982ae01b401⟩
private theorem c90 : r90.HasChecks := ⟨[(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,9),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x10060000008020240c0000010,0x6015,0,0x342020363143c01⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x100600900080200400000301c,0x7614,0,0x315c1b3a6a40485⟩
private theorem c92 : r92.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x100600900080200400000700c,0x7604,0,0x315c1bc66a404a8⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x10060090008020040c0300010,0x7614,0,0x2d58362e0a50d83⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x10060090008020040c0304000,0x7604,0,0x2d5836660a50d98⟩
private theorem c95 : r95.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩

def block23 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block23 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block23_checked (r : Entry) (h : r ∈ block23) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
