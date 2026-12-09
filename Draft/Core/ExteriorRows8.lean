module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 9 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x400800180e0000000800301c,0x4961,0,0xa912a1009805481⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r1 : Entry := ⟨0x400800180e0000000800700c,0x4960,0,0xa912a1009805488⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r2 : Entry := ⟨0x400800180e000000c8300010,0x4961,0,0xa9129d0098056c4⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r3 : Entry := ⟨0x400800180e000000c8304000,0x4960,0,0xa9129d0098056e0⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r4 : Entry := ⟨0x400800180e0001000800300c,0x6491,0,0x2dad61000d69485⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r5 : Entry := ⟨0x400800180e0001000800500c,0x9631,0,0x415b091ab44a046⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r6 : Entry := ⟨0x400800180e0001000800600c,0x9621,0,0x415b091aa44a803⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r7 : Entry := ⟨0x400800180e00010008007004,0x9630,0,0x415ac9c2b64e0a8⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r8 : Entry := ⟨0x400800180e00010008007008,0x9620,0,0x415ac9c2d44e428⟩
private theorem c8 : r8.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r9 : Entry := ⟨0x400800180e00010048304000,0x9613,0,0x595ac032ba4a0c4⟩
private theorem c9 : r9.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r10 : Entry := ⟨0x400800180e00010088304000,0x9603,0,0x595b0046b44e150⟩
private theorem c10 : r10.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r11 : Entry := ⟨0x400800180e000100c8104000,0x9612,0,0x595ac032a44a604⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r12 : Entry := ⟨0x400800180e000100c8204000,0x9602,0,0x595b0046a44e620⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r13 : Entry := ⟨0x400800180e000100c8300000,0x6491,0,0x2dad6e002169d83⟩
private theorem c13 : r13.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r14 : Entry := ⟨0x400800180e0002000800101c,0x9631,0,0x415ac91ab64e085⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r15 : Entry := ⟨0x400800180e0002000800201c,0x9621,0,0x415ac91ad44e405⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r16 : Entry := ⟨0x400800180e0002000800300c,0x6490,0,0x2dad61000d694a8⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r17 : Entry := ⟨0x400800180e00020008003014,0x9630,0,0x415b09c2b44a070⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r18 : Entry := ⟨0x400800180e00020008003018,0x9620,0,0x415b09c2a44a818⟩
private theorem c18 : r18.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r19 : Entry := ⟨0x400800180e00020048300010,0x9613,0,0x595b002ab44e142⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r20 : Entry := ⟨0x400800180e00020088300010,0x9603,0,0x595ac086ba4a0e0⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r21 : Entry := ⟨0x400800180e000200c8100010,0x9612,0,0x595b002aa44e604⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r22 : Entry := ⟨0x400800180e000200c8200010,0x9602,0,0x595ac086a44a620⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r23 : Entry := ⟨0x400800180e000200c8300000,0x6490,0,0x2dad6e002169d98⟩
private theorem c23 : r23.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3),(9,4)],by decide +kernel⟩
private def r24 : Entry := ⟨0x40080038060000000800301c,0x4951,0,0xa912a1009805481⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r25 : Entry := ⟨0x40080038060000000800700c,0x4950,0,0xa912a1009805488⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r26 : Entry := ⟨0x4008003806000000c8300010,0x4951,0,0xa9129d0098056c4⟩
private theorem c26 : r26.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r27 : Entry := ⟨0x4008003806000000c8304000,0x4950,0,0xa9129d0098056e0⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r28 : Entry := ⟨0x40080038060001000800300c,0x5491,0,0x2de561000d69485⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r29 : Entry := ⟨0x40080038060001000800500c,0x9531,0,0x415b091ab44a046⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r30 : Entry := ⟨0x40080038060001000800600c,0x9521,0,0x415b091aa44a803⟩
private theorem c30 : r30.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r31 : Entry := ⟨0x400800380600010008007004,0x9530,0,0x415ac9c2b64e0a8⟩
private theorem c31 : r31.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r32 : Entry := ⟨0x400800380600010008007008,0x9520,0,0x415ac9c2d44e428⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r33 : Entry := ⟨0x400800380600010048304000,0x9513,0,0x595ac032ba4a0c4⟩
private theorem c33 : r33.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r34 : Entry := ⟨0x400800380600010088304000,0x9503,0,0x595b0046b44e150⟩
private theorem c34 : r34.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r35 : Entry := ⟨0x4008003806000100c8104000,0x9512,0,0x595ac032a44a604⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r36 : Entry := ⟨0x4008003806000100c8204000,0x9502,0,0x595b0046a44e620⟩
private theorem c36 : r36.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r37 : Entry := ⟨0x4008003806000100c8300000,0x5491,0,0x2de56e002169d83⟩
private theorem c37 : r37.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r38 : Entry := ⟨0x40080038060002000800101c,0x9531,0,0x415ac91ab64e085⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r39 : Entry := ⟨0x40080038060002000800201c,0x9521,0,0x415ac91ad44e405⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r40 : Entry := ⟨0x40080038060002000800300c,0x5490,0,0x2de561000d694a8⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r41 : Entry := ⟨0x400800380600020008003014,0x9530,0,0x415b09c2b44a070⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r42 : Entry := ⟨0x400800380600020008003018,0x9520,0,0x415b09c2a44a818⟩
private theorem c42 : r42.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r43 : Entry := ⟨0x400800380600020048300010,0x9513,0,0x595b002ab44e142⟩
private theorem c43 : r43.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r44 : Entry := ⟨0x400800380600020088300010,0x9503,0,0x595ac086ba4a0e0⟩
private theorem c44 : r44.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r45 : Entry := ⟨0x4008003806000200c8100010,0x9512,0,0x595b002aa44e604⟩
private theorem c45 : r45.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r46 : Entry := ⟨0x4008003806000200c8200010,0x9502,0,0x595ac086a44a620⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r47 : Entry := ⟨0x4008003806000200c8300000,0x5490,0,0x2de56e002169d98⟩
private theorem c47 : r47.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4)],by decide +kernel⟩
private def r48 : Entry := ⟨0x40601900080000400000301c,0x4961,0,0xb812a100bc05244⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r49 : Entry := ⟨0x40601900080000400000700c,0x4960,0,0xb812a100bc05260⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r50 : Entry := ⟨0x4060190008000040c0300010,0x4961,0,0xa2129e00dc056c4⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r51 : Entry := ⟨0x4060190008000040c0304000,0x4960,0,0xa2129e00dc056e0⟩
private theorem c51 : r51.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r52 : Entry := ⟨0x40601900080001400000300c,0x6491,0,0x36ad62001769902⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r53 : Entry := ⟨0x40601900080001400000500c,0x9631,0,0x4e5b091ac04a046⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r54 : Entry := ⟨0x40601900080001400000600c,0x9621,0,0x4e5b091aec4a803⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r55 : Entry := ⟨0x406019000800014000007004,0x9630,0,0x4e5ac9c2c04e0a8⟩
private theorem c55 : r55.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r56 : Entry := ⟨0x406019000800014000007008,0x9620,0,0x4e5ac9c2cc4e428⟩
private theorem c56 : r56.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r57 : Entry := ⟨0x406019000800014040304000,0x9613,0,0x45dac032cc4a0c4⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r58 : Entry := ⟨0x406019000800014080304000,0x9603,0,0x45db0046c84e150⟩
private theorem c58 : r58.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r59 : Entry := ⟨0x4060190008000140c0104000,0x9612,0,0x45dac0328c4a604⟩
private theorem c59 : r59.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r60 : Entry := ⟨0x4060190008000140c0204000,0x9602,0,0x45db00468c4e620⟩
private theorem c60 : r60.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r61 : Entry := ⟨0x4060190008000140c0300000,0x6491,0,0x36a15e001969d83⟩
private theorem c61 : r61.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r62 : Entry := ⟨0x40601900080002400000101c,0x9631,0,0x4e5ac91ac04e085⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r63 : Entry := ⟨0x40601900080002400000201c,0x9621,0,0x4e5ac91acc4e405⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r64 : Entry := ⟨0x40601900080002400000300c,0x6490,0,0x36ad62001769910⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r65 : Entry := ⟨0x406019000800024000003014,0x9630,0,0x4e5b09c2c04a070⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r66 : Entry := ⟨0x406019000800024000003018,0x9620,0,0x4e5b09c2ec4a818⟩
private theorem c66 : r66.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r67 : Entry := ⟨0x406019000800024040300010,0x9613,0,0x45db002ac84e142⟩
private theorem c67 : r67.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r68 : Entry := ⟨0x406019000800024080300010,0x9603,0,0x45dac086cc4a0e0⟩
private theorem c68 : r68.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r69 : Entry := ⟨0x4060190008000240c0100010,0x9612,0,0x45db002a8c4e604⟩
private theorem c69 : r69.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r70 : Entry := ⟨0x4060190008000240c0200010,0x9602,0,0x45dac0868c4a620⟩
private theorem c70 : r70.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r71 : Entry := ⟨0x4060190008000240c0300000,0x6490,0,0x36a15e001969d98⟩
private theorem c71 : r71.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r72 : Entry := ⟨0x40601920000000400000301c,0x4951,0,0xb812a100bc05244⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r73 : Entry := ⟨0x40601920000000400000700c,0x4950,0,0xb812a100bc05260⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r74 : Entry := ⟨0x4060192000000040c0300010,0x4951,0,0xa2129e00dc056c4⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r75 : Entry := ⟨0x4060192000000040c0304000,0x4950,0,0xa2129e00dc056e0⟩
private theorem c75 : r75.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r76 : Entry := ⟨0x40601920000001400000300c,0x5491,0,0x36e562001769902⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r77 : Entry := ⟨0x40601920000001400000500c,0x9531,0,0x4e5b091ac04a046⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r78 : Entry := ⟨0x40601920000001400000600c,0x9521,0,0x4e5b091aec4a803⟩
private theorem c78 : r78.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r79 : Entry := ⟨0x406019200000014000007004,0x9530,0,0x4e5ac9c2c04e0a8⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r80 : Entry := ⟨0x406019200000014000007008,0x9520,0,0x4e5ac9c2cc4e428⟩
private theorem c80 : r80.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r81 : Entry := ⟨0x406019200000014040304000,0x9513,0,0x45dac032cc4a0c4⟩
private theorem c81 : r81.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r82 : Entry := ⟨0x406019200000014080304000,0x9503,0,0x45db0046c84e150⟩
private theorem c82 : r82.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r83 : Entry := ⟨0x4060192000000140c0104000,0x9512,0,0x45dac0328c4a604⟩
private theorem c83 : r83.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r84 : Entry := ⟨0x4060192000000140c0204000,0x9502,0,0x45db00468c4e620⟩
private theorem c84 : r84.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r85 : Entry := ⟨0x4060192000000140c0300000,0x5491,0,0x36855e001969d83⟩
private theorem c85 : r85.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r86 : Entry := ⟨0x40601920000002400000101c,0x9531,0,0x4e5ac91ac04e085⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r87 : Entry := ⟨0x40601920000002400000201c,0x9521,0,0x4e5ac91acc4e405⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r88 : Entry := ⟨0x40601920000002400000300c,0x5490,0,0x36e562001769910⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r89 : Entry := ⟨0x406019200000024000003014,0x9530,0,0x4e5b09c2c04a070⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r90 : Entry := ⟨0x406019200000024000003018,0x9520,0,0x4e5b09c2ec4a818⟩
private theorem c90 : r90.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r91 : Entry := ⟨0x406019200000024040300010,0x9513,0,0x45db002ac84e142⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r92 : Entry := ⟨0x406019200000024080300010,0x9503,0,0x45dac086cc4a0e0⟩
private theorem c92 : r92.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r93 : Entry := ⟨0x4060192000000240c0100010,0x9512,0,0x45db002a8c4e604⟩
private theorem c93 : r93.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r94 : Entry := ⟨0x4060192000000240c0200010,0x9502,0,0x45dac0868c4a620⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩
private def r95 : Entry := ⟨0x4060192000000240c0300000,0x5490,0,0x36855e001969d98⟩
private theorem c95 : r95.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,4)],by decide +kernel⟩

def block8 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block8 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block8_checked (r : Entry) (h : r ∈ block8) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
