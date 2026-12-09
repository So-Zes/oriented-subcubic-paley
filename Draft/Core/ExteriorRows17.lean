module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 18 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0xc0080030060002000800300c,0x6740,0,0x8ea264432340910⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r1 : Entry := ⟨0xc00800300600020008003014,0x6730,0,0x7aa909c06361118⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r2 : Entry := ⟨0xc00800300600020008003018,0x6720,0,0x7aa909c06362230⟩
private theorem c2 : r2.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(5,8),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r3 : Entry := ⟨0xc00800300600020048300010,0x3617,0,0x405d162d3073b42⟩
private theorem c3 : r3.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,7),(5,8),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0xc00800300600020088300010,0x673,0,0x18d9002ab0700e5⟩
private theorem c4 : r4.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,7),(5,8),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0xc008003006000200c8100010,0x6721,0,0xd2a6e90b2343c01⟩
private theorem c5 : r5.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0xc008003006000200c8200010,0x6720,0,0x7aa919a06362620⟩
private theorem c6 : r6.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0xc008003006000200c8300000,0x7460,0,0x69115d022a096e8⟩
private theorem c7 : r7.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(5,8),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0xc0080038020000000800301c,0x8154,0,0xc95230b6d8c048d⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r9 : Entry := ⟨0xc0080038020000000800700c,0x8054,0,0xc95230b6d8c04a9⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r10 : Entry := ⟨0xc008003802000000c8300010,0x5814,0,0xb594362d91a86c5⟩
private theorem c10 : r10.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r11 : Entry := ⟨0xc008003802000000c8304000,0x5804,0,0xb594366591a86e8⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r12 : Entry := ⟨0xc0080038020001000800300c,0x5184,0,0xa74412a581a84c9⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r13 : Entry := ⟨0xc0080038020001000800500c,0x1385,0,0xc4c0ee5183803ac⟩
private theorem c13 : r13.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r14 : Entry := ⟨0xc0080038020001000800600c,0x8125,0,0x691031b3530340d⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r15 : Entry := ⟨0xc00800380200010008007004,0x3805,0,0xb63012a59385b18⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r16 : Entry := ⟨0xc00800380200010008007008,0x2580,0,0x274ad223054b548⟩
private theorem c16 : r16.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r17 : Entry := ⟨0xc00800380200010048304000,0x5381,0,0xa744ad1881aa383⟩
private theorem c17 : r17.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r18 : Entry := ⟨0xc00800380200010088304000,0x5380,0,0xa745ad4081ab350⟩
private theorem c18 : r18.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r19 : Entry := ⟨0xc008003802000100c8104000,0x5812,0,0x16348030942a604⟩
private theorem c19 : r19.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r20 : Entry := ⟨0xc008003802000100c8204000,0x5802,0,0x16350044942ba10⟩
private theorem c20 : r20.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r21 : Entry := ⟨0xc008003802000100c8300000,0x8451,0,0x89035d035301d83⟩
private theorem c21 : r21.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r22 : Entry := ⟨0xc0080038020002000800101c,0x3815,0,0xb63012359385b03⟩
private theorem c22 : r22.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0xc0080038020002000800201c,0x2581,0,0x274ad207054b541⟩
private theorem c23 : r23.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0xc0080038020002000800300c,0x5084,0,0xa744123581a84c9⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0xc00800380200020008003014,0x385,0,0xc4c0ee8983803a5⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0xc00800380200020008003018,0x8025,0,0x691031975303429⟩
private theorem c26 : r26.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0xc00800380200020048300010,0x5381,0,0xa745ad0881ab342⟩
private theorem c27 : r27.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0xc00800380200020088300010,0x5380,0,0xa744adc081aa398⟩
private theorem c28 : r28.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0xc008003802000200c8100010,0x5812,0,0x16350028942ba02⟩
private theorem c29 : r29.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0xc008003802000200c8200010,0x5802,0,0x16348084942a620⟩
private theorem c30 : r30.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0xc008003802000200c8300000,0x8450,0,0x89035d035301d98⟩
private theorem c31 : r31.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,7),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0xc0080038040000000800301c,0x5714,0,0xbac41b3983a8903⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r33 : Entry := ⟨0xc0080038040000000800700c,0x5704,0,0xbac41bc583a8918⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r34 : Entry := ⟨0xc008003804000000c8300010,0x7154,0,0xc95219b5aa4090d⟩
private theorem c34 : r34.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r35 : Entry := ⟨0xc008003804000000c8304000,0x7054,0,0xc95219b5aa40929⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r36 : Entry := ⟨0xc0080038040001000800300c,0x5714,0,0xae942b2583a8902⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r37 : Entry := ⟨0xc0080038040001000800500c,0x5731,0,0x12b48918e32a103⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r38 : Entry := ⟨0xc0080038040001000800600c,0x5721,0,0x12b4891883aa206⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r39 : Entry := ⟨0xc00800380400010008007004,0x5730,0,0xb2b58980e32d118⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r40 : Entry := ⟨0xc00800380400010008007008,0x5720,0,0xb2b5898083ab230⟩
private theorem c40 : r40.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r41 : Entry := ⟨0xc00800380400010048304000,0x1573,0,0x38cac050318a0ec⟩
private theorem c41 : r41.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r42 : Entry := ⟨0xc00800380400010088304000,0x573,0,0x38cb402831890e5⟩
private theorem c42 : r42.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r43 : Entry := ⟨0xc008003804000100c8104000,0x5721,0,0x12b46908a22a604⟩
private theorem c43 : r43.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r44 : Entry := ⟨0xc008003804000100c8204000,0x5720,0,0xae95a940a22bc08⟩
private theorem c44 : r44.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r45 : Entry := ⟨0xc008003804000100c8300000,0x7451,0,0x89035d031b016c5⟩
private theorem c45 : r45.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r46 : Entry := ⟨0xc0080038040002000800101c,0x5731,0,0xb2b58910e32d103⟩
private theorem c46 : r46.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r47 : Entry := ⟨0xc0080038040002000800201c,0x5721,0,0xb2b5891083ab206⟩
private theorem c47 : r47.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r48 : Entry := ⟨0xc0080038040002000800300c,0x5704,0,0xae942b2583a8910⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0xc00800380400020008003014,0x5730,0,0x12b489c0e32a118⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0xc00800380400020008003018,0x5720,0,0x12b489c083aa230⟩
private theorem c50 : r50.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0xc00800380400020048300010,0x1573,0,0x38cb404431890ec⟩
private theorem c51 : r51.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0xc00800380400020088300010,0x573,0,0x38cac088318a0e5⟩
private theorem c52 : r52.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0xc008003804000200c8100010,0x5721,0,0xae95a908a22bc01⟩
private theorem c53 : r53.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0xc008003804000200c8200010,0x5720,0,0x12b46940a22a620⟩
private theorem c54 : r54.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0xc008003804000200c8300000,0x7450,0,0x89035d031b016e8⟩
private theorem c55 : r55.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(5,8),(6,7),(6,8),(6,9),(8,3),(9,4),(9,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0xc0201920000000400000301c,0x8614,0,0xc8d62d2ddc40246⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0xc0201920000000400000700c,0x8604,0,0xc8d62d65dc40270⟩
private theorem c57 : r57.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0xc020192000000040c0300010,0x6184,0,0x64aa23b70948d8b⟩
private theorem c58 : r58.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0xc020192000000040c0304000,0x6084,0,0x64aa23b70948d99⟩
private theorem c59 : r59.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0xc0201920000001400000300c,0x4861,0,0xb4148910962d900⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0xc0201920000001400000500c,0x1836,0,0x3684ce50962a02b⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0xc0201920000001400000600c,0x8621,0,0x4a5d0919dc44206⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0xc02019200000014000007004,0x836,0,0x36854e88962b035⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0xc02019200000014000007008,0x8620,0,0x4a5cc9c1dc45818⟩
private theorem c64 : r64.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0xc02019200000014040304000,0x6831,0,0xd6a04e0c1351142⟩
private theorem c65 : r65.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0xc02019200000014080304000,0x6830,0,0x76a14e61135e0e0⟩
private theorem c66 : r66.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0xc020192000000140c0104000,0x8612,0,0x9d88032dc42604⟩
private theorem c67 : r67.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0xc020192000000140c0204000,0x8602,0,0x9d90045dc45620⟩
private theorem c68 : r68.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0xc020192000000140c0300000,0x8641,0,0x9d86d09dc406c4⟩
private theorem c69 : r69.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0xc0201920000002400000101c,0x1836,0,0x36854e50962b02e⟩
private theorem c70 : r70.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0xc0201920000002400000201c,0x8621,0,0x4a5cc919dc45803⟩
private theorem c71 : r71.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0xc0201920000002400000300c,0x4860,0,0xb4148980962d900⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0xc02019200000024000003014,0x836,0,0x3684ce88962a01d⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0xc02019200000024000003018,0x8620,0,0x4a5d09c1dc44230⟩
private theorem c74 : r74.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0xc02019200000024040300010,0x6831,0,0x76a14e0d135e0c4⟩
private theorem c75 : r75.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0xc02019200000024080300010,0x6830,0,0xd6a04e601351150⟩
private theorem c76 : r76.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0xc020192000000240c0100010,0x8612,0,0x9d90029dc45604⟩
private theorem c77 : r77.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0xc020192000000240c0200010,0x8602,0,0x9d88086dc42620⟩
private theorem c78 : r78.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0xc020192000000240c0300000,0x8640,0,0x9d86d41dc406e0⟩
private theorem c79 : r79.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(6,9),(7,2),(7,5),(7,6),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0xc0281820000000000800301c,0x6184,0,0x64aa10b7094848d⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0xc0281820000000000800700c,0x6084,0,0x64aa10b709484a9⟩
private theorem c81 : r81.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0xc028182000000000c8300010,0x8614,0,0xc8d62436d050d83⟩
private theorem c82 : r82.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r83 : Entry := ⟨0xc028182000000000c8304000,0x8604,0,0xc8d63666d050d98⟩
private theorem c83 : r83.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r84 : Entry := ⟨0xc0281820000001000800300c,0x8641,0,0xc8d66409dc40481⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r85 : Entry := ⟨0xc0281820000001000800500c,0x6381,0,0x84aa6c0c0762244⟩
private theorem c85 : r85.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r86 : Entry := ⟨0xc0281820000001000800600c,0x2861,0,0x561d12051c1c541⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r87 : Entry := ⟨0xc02818200000010008007004,0x6380,0,0x64ab6c610766260⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r88 : Entry := ⟨0xc02818200000010008007008,0x2860,0,0x561cd2209c1b548⟩
private theorem c88 : r88.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r89 : Entry := ⟨0xc02818200000010048304000,0x1386,0,0x2706ed408a1226b⟩
private theorem c89 : r89.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r90 : Entry := ⟨0xc02818200000010088304000,0x3860,0,0x561d93811c1eb50⟩
private theorem c90 : r90.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r91 : Entry := ⟨0xc028182000000100c8104000,0x6821,0,0xd6a0710c1351a02⟩
private theorem c91 : r91.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r92 : Entry := ⟨0xc028182000000100c8204000,0x6820,0,0x76a17161135e620⟩
private theorem c92 : r92.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r93 : Entry := ⟨0xc028182000000100c8300000,0x8641,0,0x9d8760ed050d81⟩
private theorem c93 : r93.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r94 : Entry := ⟨0xc0281820000002000800101c,0x6381,0,0x64ab6c0d0766244⟩
private theorem c94 : r94.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩
private def r95 : Entry := ⟨0xc0281820000002000800201c,0x2861,0,0x561cd2049c1b541⟩
private theorem c95 : r95.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(6,9),(7,5),(7,6),(8,3),(8,5),(9,4),(9,5)],by decide +kernel⟩

def block17 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block17 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block17_checked (r : Entry) (h : r ∈ block17) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
