module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 10 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x40681800080000000800301c,0x4961,0,0xa3128c00ba05903⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r1 : Entry := ⟨0x40681800080000000800700c,0x4960,0,0xa3128c00ba05918⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r2 : Entry := ⟨0x4068180008000000c8300010,0x4961,0,0xb012b300ea056c4⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r3 : Entry := ⟨0x4068180008000000c8304000,0x4960,0,0xb012b300ea056e0⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r4 : Entry := ⟨0x40681800080001000800300c,0x6491,0,0x36a154001769485⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r5 : Entry := ⟨0x40681800080001000800500c,0x9631,0,0x51db091aec4a103⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r6 : Entry := ⟨0x40681800080001000800600c,0x9621,0,0x51db091a884a206⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r7 : Entry := ⟨0x406818000800010008007004,0x9630,0,0x51dac9c2e84e0a8⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r8 : Entry := ⟨0x406818000800010008007008,0x9620,0,0x51dac9c2884e428⟩
private theorem c8 : r8.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r9 : Entry := ⟨0x406818000800010048304000,0x9613,0,0x4cdac032e04a0c4⟩
private theorem c9 : r9.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r10 : Entry := ⟨0x406818000800010088304000,0x9603,0,0x4cdb0046e04e0e0⟩
private theorem c10 : r10.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r11 : Entry := ⟨0x4068180008000100c8104000,0x9612,0,0x4cdac032e84a604⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r12 : Entry := ⟨0x4068180008000100c8204000,0x9602,0,0x4cdb0046e84e620⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r13 : Entry := ⟨0x4068180008000100c8300000,0x6491,0,0x36a1730019696c5⟩
private theorem c13 : r13.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r14 : Entry := ⟨0x40681800080002000800101c,0x9631,0,0x51dac91ae84e085⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r15 : Entry := ⟨0x40681800080002000800201c,0x9621,0,0x51dac91a884e405⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r16 : Entry := ⟨0x40681800080002000800300c,0x6490,0,0x36a1540017694a8⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r17 : Entry := ⟨0x406818000800020008003014,0x9630,0,0x51db09c2ec4a118⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r18 : Entry := ⟨0x406818000800020008003018,0x9620,0,0x51db09c2884a230⟩
private theorem c18 : r18.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r19 : Entry := ⟨0x406818000800020048300010,0x9613,0,0x4cdb002ae04e0c4⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r20 : Entry := ⟨0x406818000800020088300010,0x9603,0,0x4cdac086e04a0e0⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r21 : Entry := ⟨0x4068180008000200c8100010,0x9612,0,0x4cdb002ae84e604⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r22 : Entry := ⟨0x4068180008000200c8200010,0x9602,0,0x4cdac086e84a620⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r23 : Entry := ⟨0x4068180008000200c8300000,0x6490,0,0x36a1730019696e8⟩
private theorem c23 : r23.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r24 : Entry := ⟨0x40681820000000000800301c,0x4951,0,0xa3128c00ba05903⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r25 : Entry := ⟨0x40681820000000000800700c,0x4950,0,0xa3128c00ba05918⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r26 : Entry := ⟨0x4068182000000000c8300010,0x4951,0,0xb012b300ea056c4⟩
private theorem c26 : r26.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r27 : Entry := ⟨0x4068182000000000c8304000,0x4950,0,0xb012b300ea056e0⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r28 : Entry := ⟨0x40681820000001000800300c,0x5491,0,0x36e554001769485⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r29 : Entry := ⟨0x40681820000001000800500c,0x9531,0,0x51db091aec4a103⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r30 : Entry := ⟨0x40681820000001000800600c,0x9521,0,0x51db091a884a206⟩
private theorem c30 : r30.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r31 : Entry := ⟨0x406818200000010008007004,0x9530,0,0x51dac9c2e84e0a8⟩
private theorem c31 : r31.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r32 : Entry := ⟨0x406818200000010008007008,0x9520,0,0x51dac9c2884e428⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r33 : Entry := ⟨0x406818200000010048304000,0x9513,0,0x4cdac032e04a0c4⟩
private theorem c33 : r33.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r34 : Entry := ⟨0x406818200000010088304000,0x9503,0,0x4cdb0046e04e0e0⟩
private theorem c34 : r34.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r35 : Entry := ⟨0x4068182000000100c8104000,0x9512,0,0x4cdac032e84a604⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r36 : Entry := ⟨0x4068182000000100c8204000,0x9502,0,0x4cdb0046e84e620⟩
private theorem c36 : r36.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r37 : Entry := ⟨0x4068182000000100c8300000,0x5491,0,0x3685730019696c5⟩
private theorem c37 : r37.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r38 : Entry := ⟨0x40681820000002000800101c,0x9531,0,0x51dac91ae84e085⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r39 : Entry := ⟨0x40681820000002000800201c,0x9521,0,0x51dac91a884e405⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r40 : Entry := ⟨0x40681820000002000800300c,0x5490,0,0x36e5540017694a8⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r41 : Entry := ⟨0x406818200000020008003014,0x9530,0,0x51db09c2ec4a118⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r42 : Entry := ⟨0x406818200000020008003018,0x9520,0,0x51db09c2884a230⟩
private theorem c42 : r42.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r43 : Entry := ⟨0x406818200000020048300010,0x9513,0,0x4cdb002ae04e0c4⟩
private theorem c43 : r43.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r44 : Entry := ⟨0x406818200000020088300010,0x9503,0,0x4cdac086e04a0e0⟩
private theorem c44 : r44.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r45 : Entry := ⟨0x4068182000000200c8100010,0x9512,0,0x4cdb002ae84e604⟩
private theorem c45 : r45.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r46 : Entry := ⟨0x4068182000000200c8200010,0x9502,0,0x4cdac086e84a620⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r47 : Entry := ⟨0x4068182000000200c8300000,0x5490,0,0x3685730019696e8⟩
private theorem c47 : r47.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r48 : Entry := ⟨0x800000280202010008005004,0x6105,2,0x611040ce88c40d1⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(6,7),(6,9),(9,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0x800000280202010008304000,0x651,2,0x20670606068a183⟩
private theorem c49 : r49.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(4,0),(4,9),(5,7),(6,7),(6,9),(9,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0x800000280202020008001014,0x6015,2,0x6110407a88c40ca⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(6,7),(6,9),(9,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0x800000280202020008300010,0x1650,2,0x20670622068a198⟩
private theorem c51 : r51.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(4,1),(4,9),(5,7),(6,7),(6,9),(9,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0x800000300402014000006008,0x6105,2,0x681040cec0c4611⟩
private theorem c52 : r52.HasChecks := ⟨[(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,8),(6,8),(6,9),(9,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0x8000003004020140c0004000,0x651,2,0x20673006308ac03⟩
private theorem c53 : r53.HasChecks := ⟨[(1,4),(3,0),(3,1),(3,8),(4,0),(4,9),(5,8),(6,8),(6,9),(9,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0x800000300402024000002018,0x6015,2,0x6810407ac0c460a⟩
private theorem c54 : r54.HasChecks := ⟨[(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,8),(6,8),(6,9),(9,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0x8000003004020240c0000010,0x1650,2,0x20673022308ac18⟩
private theorem c55 : r55.HasChecks := ⟨[(0,4),(3,0),(3,1),(3,8),(4,1),(4,9),(5,8),(6,8),(6,9),(9,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0x80000118060200400000301c,0x6941,0,0xada44c00e168903⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0x80000118060200400000700c,0x6940,0,0xada44c00e168918⟩
private theorem c57 : r57.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0x8000011806020040c0300010,0x6941,0,0xada475008568d83⟩
private theorem c58 : r58.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0x8000011806020040c0304000,0x6940,0,0xada475008568d98⟩
private theorem c59 : r59.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0x80000118060201400000300c,0x6941,0,0xb9a46408e168902⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0x80000118060201400000500c,0x6931,0,0xae250918a16c046⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0x80000118060201400000600c,0x6921,0,0xae250918ed54405⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0x800001180602014000007004,0x6930,0,0xae24c9c0a16e0a8⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0x800001180602014000007008,0x6920,0,0xae24c9c0ed56428⟩
private theorem c64 : r64.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0x800001180602014040304000,0x6913,0,0xb1a4c030a56c181⟩
private theorem c65 : r65.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0x800001180602014080304000,0x6903,0,0xb1a50044a56e0e0⟩
private theorem c66 : r66.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0x8000011806020140c0104000,0x6912,0,0xb1a4c0308d6cc01⟩
private theorem c67 : r67.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0x8000011806020140c0204000,0x6902,0,0xb1a500448d6e620⟩
private theorem c68 : r68.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0x8000011806020140c0300000,0x6941,0,0xae24760c8568d81⟩
private theorem c69 : r69.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0x80000118060202400000101c,0x6931,0,0xae24c918a16e085⟩
private theorem c70 : r70.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0x80000118060202400000201c,0x6921,0,0xae24c918ed56405⟩
private theorem c71 : r71.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0x80000118060202400000300c,0x6940,0,0xb9a46460e168910⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0x800001180602024000003014,0x6930,0,0xae2509c0a16c070⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0x800001180602024000003018,0x6920,0,0xae2509c0ed54428⟩
private theorem c74 : r74.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0x800001180602024040300010,0x6913,0,0xb1a50028a56e0c4⟩
private theorem c75 : r75.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0x800001180602024080300010,0x6903,0,0xb1a4c084a56c188⟩
private theorem c76 : r76.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0x8000011806020240c0100010,0x6912,0,0xb1a500288d6e604⟩
private theorem c77 : r77.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0x8000011806020240c0200010,0x6902,0,0xb1a4c0848d6cc08⟩
private theorem c78 : r78.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0x8000011806020240c0300000,0x6940,0,0xae2476608568d88⟩
private theorem c79 : r79.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0x800001280202010000005004,0x1605,2,0x60e0852f0884159⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(1,2),(1,4),(4,0),(4,9),(5,7),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0x800001280202010000304000,0x6150,1,0xacd19801e2c54288c3188⟩
private theorem c81 : r81.HasChecks := ⟨[(1,4),(2,0),(2,1),(4,0),(4,9),(5,7),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0x800001280202020000001014,0x1650,2,0x20670222068a118⟩
private theorem c82 : r82.HasChecks := ⟨[(0,2),(0,4),(1,2),(4,1),(4,9),(5,7),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r83 : Entry := ⟨0x800001280202020000300010,0x5160,1,0x10a59198419c4540881c188⟩
private theorem c83 : r83.HasChecks := ⟨[(0,4),(2,0),(2,1),(4,1),(4,9),(5,7),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r84 : Entry := ⟨0x80000128060200400000301c,0x1684,0,0x445c244d0a58c2d⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r85 : Entry := ⟨0x80000128060200400000700c,0x684,0,0x445c24690a58c2d⟩
private theorem c85 : r85.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r86 : Entry := ⟨0x8000012806020040c0300010,0x4681,0,0xc550b3010a5dd81⟩
private theorem c86 : r86.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r87 : Entry := ⟨0x8000012806020040c0304000,0x4680,0,0xc550b3010a5dd98⟩
private theorem c87 : r87.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r88 : Entry := ⟨0x80000128060201400000300c,0x6814,0,0x95a21d251170902⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r89 : Entry := ⟨0x80000128060201400000500c,0x6831,0,0x772889191171103⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r90 : Entry := ⟨0x80000128060201400000600c,0x6821,0,0x772889191d61803⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r91 : Entry := ⟨0x800001280602014000007004,0x6830,0,0x772989801d63070⟩
private theorem c91 : r91.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r92 : Entry := ⟨0x800001280602014000007008,0x6820,0,0x772989801d65818⟩
private theorem c92 : r92.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r93 : Entry := ⟨0x800001280602014040304000,0x6831,0,0x77284b1715420c4⟩
private theorem c93 : r93.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r94 : Entry := ⟨0x800001280602014080304000,0x6830,0,0x77298ba01d650e0⟩
private theorem c94 : r94.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩
private def r95 : Entry := ⟨0x8000012806020140c0104000,0x1682,0,0x758c051067062c⟩
private theorem c95 : r95.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,9),(7,2),(9,5)],by decide +kernel⟩

def block9 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block9 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block9_checked (r : Entry) (h : r ∈ block9) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
