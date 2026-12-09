module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 5 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x70020040001002,0x4023,16,0x300d1000cc188002a019⟩
private theorem c0 : r0.HasChecks := ⟨[(0,1),(1,2),(3,0),(4,1),(5,2),(5,3),(5,4)],by decide +kernel⟩
private def r1 : Entry := ⟨0x70020040001004,0x1043,5,0xcc11000310d1000c03440018149⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(1,2),(3,0),(4,1),(5,2),(5,3),(5,4)],by decide +kernel⟩
private def r2 : Entry := ⟨0x200002180108002,0x725,9,0x1000bb0020086b008031680200c19⟩
private theorem c2 : r2.HasChecks := ⟨[(0,1),(1,5),(2,0),(3,1),(3,2),(3,7),(5,7)],by decide +kernel⟩
private def r3 : Entry := ⟨0x200412184108002,0x4765,4,0x8466290081a6a40205972⟩
private theorem c3 : r3.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,7)],by decide +kernel⟩
private def r4 : Entry := ⟨0x240012080008002,0x743,5,0x204c0200231022008c00880230011⟩
private theorem c4 : r4.HasChecks := ⟨[(0,1),(1,5),(3,1),(3,7),(4,0),(5,4),(5,7)],by decide +kernel⟩
private def r5 : Entry := ⟨0x240402184108002,0x674,6,0x6b035000cc028c0058a32⟩
private theorem c5 : r5.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,2),(3,7),(4,6),(5,4),(5,7)],by decide +kernel⟩
private def r6 : Entry := ⟨0x240412084108002,0x2736,1,0x6132ec010b8e6402330e0⟩
private theorem c6 : r6.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,7),(4,0),(4,6),(5,4),(5,7)],by decide +kernel⟩
private def r7 : Entry := ⟨0x240412104108002,0x6731,0,0x2a34d180361043⟩
private theorem c7 : r7.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7)],by decide +kernel⟩
private def r8 : Entry := ⟨0x240412184008002,0x672,4,0x302c1e00173038005ca15⟩
private theorem c8 : r8.HasChecks := ⟨[(0,1),(1,5),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7)],by decide +kernel⟩
private def r9 : Entry := ⟨0x240412184100002,0x6751,0,0x2a35d180341c43⟩
private theorem c9 : r9.HasChecks := ⟨[(0,1),(2,0),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7)],by decide +kernel⟩
private def r10 : Entry := ⟨0x240412184108000,0x7160,4,0xc6e5a00304e5200a1d948⟩
private theorem c10 : r10.HasChecks := ⟨[(1,5),(2,0),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7)],by decide +kernel⟩
private def r11 : Entry := ⟨0x14000000000802414,0x4361,10,0xc43020010e2040043541⟩
private theorem c11 : r11.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(6,2),(6,4)],by decide +kernel⟩
private def r12 : Entry := ⟨0x14008200000000414,0x6152,1,0xc801d0062004c00c500b⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,4),(1,0),(4,5),(5,1),(6,2),(6,4)],by decide +kernel⟩
private def r13 : Entry := ⟨0x80000002184100002,0x716,13,0x800599008025380200cc5⟩
private theorem c13 : r13.HasChecks := ⟨[(0,1),(2,0),(2,6),(3,1),(3,2),(3,7),(6,7)],by decide +kernel⟩
private def r14 : Entry := ⟨0x80000412104100000,0x743,10,0x3030840220410c0541043⟩
private theorem c14 : r14.HasChecks := ⟨[(2,0),(2,6),(3,2),(3,7),(4,0),(4,6),(6,7)],by decide +kernel⟩
private def r15 : Entry := ⟨0x80040012184108002,0x5764,1,0x658c0c011c04440218ccc⟩
private theorem c15 : r15.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,2),(3,7),(4,0),(5,4),(6,7)],by decide +kernel⟩
private def r16 : Entry := ⟨0x80040402184108002,0x4570,0,0xcab320018d760⟩
private theorem c16 : r16.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,2),(3,7),(4,6),(5,4),(6,7)],by decide +kernel⟩
private def r17 : Entry := ⟨0x80040412084108002,0x5732,0,0x29508a4032800c⟩
private theorem c17 : r17.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,7),(4,0),(4,6),(5,4),(6,7)],by decide +kernel⟩
private def r18 : Entry := ⟨0x80040412104108002,0x1735,1,0x68135a01504bd4038211e⟩
private theorem c18 : r18.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,2),(3,7),(4,0),(4,6),(5,4),(6,7)],by decide +kernel⟩
private def r19 : Entry := ⟨0x80040412180108002,0x5762,0,0x29518a4022ec19⟩
private theorem c19 : r19.HasChecks := ⟨[(0,1),(1,5),(2,0),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(6,7)],by decide +kernel⟩
private def r20 : Entry := ⟨0x80040412184008002,0x5270,0,0x84e52000eec48⟩
private theorem c20 : r20.HasChecks := ⟨[(0,1),(1,5),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(6,7)],by decide +kernel⟩
private def r21 : Entry := ⟨0x80040412184108000,0x7501,6,0xd6b830199b004040bb80⟩
private theorem c21 : r21.HasChecks := ⟨[(1,5),(2,0),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(6,7)],by decide +kernel⟩
private def r22 : Entry := ⟨0x80200002184008000,0x6521,5,0x8833000688c4001a230000448a00⟩
private theorem c22 : r22.HasChecks := ⟨[(1,5),(2,6),(3,1),(3,2),(3,7),(5,7),(6,7)],by decide +kernel⟩
private def r23 : Entry := ⟨0x80200410184108002,0x3754,0,0x2c213d00300a32⟩
private theorem c23 : r23.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,2),(4,0),(4,6),(5,7),(6,7)],by decide +kernel⟩
private def r24 : Entry := ⟨0x80200412084108002,0x3542,0,0x32a50680448a34⟩
private theorem c24 : r24.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,7),(4,0),(4,6),(5,7),(6,7)],by decide +kernel⟩
private def r25 : Entry := ⟨0x80200412104108002,0x5143,2,0x152c4d40899055⟩
private theorem c25 : r25.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,2),(3,7),(4,0),(4,6),(5,7),(6,7)],by decide +kernel⟩
private def r26 : Entry := ⟨0x80200412180108002,0x2645,0,0x1504aac044035a⟩
private theorem c26 : r26.HasChecks := ⟨[(0,1),(1,5),(2,0),(3,1),(3,2),(3,7),(4,0),(4,6),(5,7),(6,7)],by decide +kernel⟩
private def r27 : Entry := ⟨0x80200412184008002,0x4520,1,0x15bc48023581200b0b620⟩
private theorem c27 : r27.HasChecks := ⟨[(0,1),(1,5),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,7),(6,7)],by decide +kernel⟩
private def r28 : Entry := ⟨0x80200412184108000,0x4501,4,0xa666010103ae00040db80⟩
private theorem c28 : r28.HasChecks := ⟨[(1,5),(2,0),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,7),(6,7)],by decide +kernel⟩
private def r29 : Entry := ⟨0x80240010184108002,0x6437,1,0xf32ac006a8a7800f1055⟩
private theorem c29 : r29.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,2),(4,0),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r30 : Entry := ⟨0x80240012084108002,0x4623,0,0x152818c044d022⟩
private theorem c30 : r30.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,7),(4,0),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r31 : Entry := ⟨0x80240012104108002,0x4613,0,0x15a8438044d106⟩
private theorem c31 : r31.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,2),(3,7),(4,0),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r32 : Entry := ⟨0x80240012184008002,0x4620,1,0x8d304801a5b1200a4b620⟩
private theorem c32 : r32.HasChecks := ⟨[(0,1),(1,5),(2,6),(3,1),(3,2),(3,7),(4,0),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r33 : Entry := ⟨0x80240012184100002,0x1456,0,0x1036e4002019ab⟩
private theorem c33 : r33.HasChecks := ⟨[(0,1),(2,0),(2,6),(3,1),(3,2),(3,7),(4,0),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r34 : Entry := ⟨0x80240012184108000,0x461,0,0x11368080221cc5⟩
private theorem c34 : r34.HasChecks := ⟨[(1,5),(2,0),(2,6),(3,1),(3,2),(3,7),(4,0),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r35 : Entry := ⟨0x80240400184108002,0x4307,1,0x173729003b966401732d0⟩
private theorem c35 : r35.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,2),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r36 : Entry := ⟨0x80240402080008000,0x4163,4,0x46e02002058020081d008⟩
private theorem c36 : r36.HasChecks := ⟨[(1,5),(3,1),(3,7),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r37 : Entry := ⟨0x80240402084108002,0x3042,6,0x333022022058b00ca8419⟩
private theorem c37 : r37.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,1),(3,7),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r38 : Entry := ⟨0x80240402104000000,0x4253,15,0x54b1000152c10008c2040⟩
private theorem c38 : r38.HasChecks := ⟨[(2,6),(3,2),(3,7),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r39 : Entry := ⟨0x80240402104108002,0x3104,0,0x19c14a40468b88⟩
private theorem c39 : r39.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(3,2),(3,7),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r40 : Entry := ⟨0x80240402180108002,0x4026,1,0x2330630089b1680813629⟩
private theorem c40 : r40.HasChecks := ⟨[(0,1),(1,5),(2,0),(3,1),(3,2),(3,7),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r41 : Entry := ⟨0x80240402184100002,0x4150,16,0xa589880102ee400302cc8⟩
private theorem c41 : r41.HasChecks := ⟨[(0,1),(2,0),(2,6),(3,1),(3,2),(3,7),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r42 : Entry := ⟨0x80240410000008002,0x6107,1,0xee0190067004400ee008⟩
private theorem c42 : r42.HasChecks := ⟨[(0,1),(1,5),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r43 : Entry := ⟨0x80240410004100000,0x725,10,0x3020c40220410c0541043⟩
private theorem c43 : r43.HasChecks := ⟨[(2,0),(2,6),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r44 : Entry := ⟨0x80240410180108002,0x3762,1,0x67062c01113064023362c⟩
private theorem c44 : r44.HasChecks := ⟨[(0,1),(1,5),(2,0),(3,1),(3,2),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r45 : Entry := ⟨0x80240410184008002,0x2370,0,0xccea40019d350⟩
private theorem c45 : r45.HasChecks := ⟨[(0,1),(1,5),(2,6),(3,1),(3,2),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r46 : Entry := ⟨0x80240410184100002,0x3751,1,0x68d7460102f3140384705⟩
private theorem c46 : r46.HasChecks := ⟨[(0,1),(2,0),(2,6),(3,1),(3,2),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r47 : Entry := ⟨0x80240410184108000,0x1370,0,0x896e4001732e8⟩
private theorem c47 : r47.HasChecks := ⟨[(1,5),(2,0),(2,6),(3,1),(3,2),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r48 : Entry := ⟨0x80240412084100002,0x5132,0,0x19508a4046800c⟩
private theorem c48 : r48.HasChecks := ⟨[(0,1),(2,0),(2,6),(3,1),(3,7),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r49 : Entry := ⟨0x80240412084108000,0x2130,1,0x42e2d802998e40042e0c8⟩
private theorem c49 : r49.HasChecks := ⟨[(1,5),(2,0),(2,6),(3,1),(3,7),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r50 : Entry := ⟨0x80240412100108002,0x6231,0,0x1a34d18054b045⟩
private theorem c50 : r50.HasChecks := ⟨[(0,1),(1,5),(2,0),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r51 : Entry := ⟨0x80240412104008002,0x3102,1,0xa6661900cc3044089d608⟩
private theorem c51 : r51.HasChecks := ⟨[(0,1),(1,5),(2,6),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r52 : Entry := ⟨0x80240412180100002,0x2561,2,0x3c710c0654cc5⟩
private theorem c52 : r52.HasChecks := ⟨[(0,1),(2,0),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r53 : Entry := ⟨0x80240412180108000,0x1026,0,0x8cc1540816629⟩
private theorem c53 : r53.HasChecks := ⟨[(1,5),(2,0),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r54 : Entry := ⟨0x80240412184000002,0x5120,10,0x225cc802274180089d050⟩
private theorem c54 : r54.HasChecks := ⟨[(0,1),(2,6),(3,1),(3,2),(3,7),(4,0),(4,6),(5,4),(5,7),(6,7)],by decide +kernel⟩
private def r55 : Entry := ⟨0x580600000000342008,0x6235,0,0x12200d18254006b⟩
private theorem c55 : r55.HasChecks := ⟨[(0,3),(1,3),(1,8),(2,0),(2,1),(5,7),(5,8),(6,7),(6,8),(7,0)],by decide +kernel⟩
private def r56 : Entry := ⟨0x118060000400000300c,0x6510,7,0x16960a005ac8280⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(5,7),(5,8),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r57 : Entry := ⟨0x11806000040c0300000,0x6510,7,0x16961e005ac8780⟩
private theorem c57 : r57.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1180e0200400000301c,0x9461,0,0x4e9352069221880⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r59 : Entry := ⟨0x1180e0200400000700c,0x9460,0,0x4e9352229221880⟩
private theorem c59 : r59.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r60 : Entry := ⟨0x1180e020040c0300010,0x9461,0,0x55135b129221cc0⟩
private theorem c60 : r60.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r61 : Entry := ⟨0x1180e020040c0304000,0x9460,0,0x55135b829221cc0⟩
private theorem c61 : r61.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r62 : Entry := ⟨0x1180e0201400000300c,0x1946,0,0xa48863489800dac⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r63 : Entry := ⟨0x1180e0201400000500c,0x3961,0,0xae925214a204a81⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r64 : Entry := ⟨0x1180e0201400000600c,0x2961,0,0xae925214c204541⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1180e02014000007004,0x6390,0,0x3b29a980216b270⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1180e02014000007008,0x9620,0,0x485b4982a64b230⟩
private theorem c66 : r66.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r67 : Entry := ⟨0x1180e02014040304000,0x9613,0,0x4b5b402aa649142⟩
private theorem c67 : r67.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1180e02014080304000,0x6093,0,0x322101542d6e011⟩
private theorem c68 : r68.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r69 : Entry := ⟨0x1180e020140c0104000,0x9612,0,0x4b5b402aa649a02⟩
private theorem c69 : r69.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r70 : Entry := ⟨0x1180e020140c0204000,0x6092,0,0x2dad08542d6e011⟩
private theorem c70 : r70.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r71 : Entry := ⟨0x1180e020140c0300000,0x1946,0,0xa48845489400929⟩
private theorem c71 : r71.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1180e0202400000101c,0x6391,0,0x3b29a910216b246⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1180e0202400000201c,0x9621,0,0x485b4912a64b206⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1180e0202400000300c,0x946,0,0xa48863489800d95⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r75 : Entry := ⟨0x1180e02024000003014,0x3960,0,0xae9252a0a204a88⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r76 : Entry := ⟨0x1180e02024000003018,0x2960,0,0xae9252a0c204548⟩
private theorem c76 : r76.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r77 : Entry := ⟨0x1180e02024040300010,0x6193,0,0x322101a82d6e00a⟩
private theorem c77 : r77.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r78 : Entry := ⟨0x1180e02024080300010,0x9603,0,0x4b5b4046a649150⟩
private theorem c78 : r78.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r79 : Entry := ⟨0x1180e020240c0100010,0x6192,0,0x2dad08a82d6e00a⟩
private theorem c79 : r79.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r80 : Entry := ⟨0x1180e020240c0200010,0x9602,0,0x4b5b4046a649a10⟩
private theorem c80 : r80.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1180e020240c0300000,0x946,0,0xa4884548940090d⟩
private theorem c81 : r81.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(7,2)],by decide +kernel⟩
private def r82 : Entry := ⟨0x138060200400000301c,0x9451,0,0x4e9352069301880⟩
private theorem c82 : r82.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r83 : Entry := ⟨0x138060200400000700c,0x9450,0,0x4e9352229301880⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r84 : Entry := ⟨0x13806020040c0300010,0x9451,0,0x55135b129301cc0⟩
private theorem c84 : r84.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r85 : Entry := ⟨0x13806020040c0304000,0x9450,0,0x55135b829301cc0⟩
private theorem c85 : r85.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r86 : Entry := ⟨0x138060201400000300c,0x1945,0,0xa4c063489400dac⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r87 : Entry := ⟨0x138060201400000500c,0x3951,0,0xae925214a204a81⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r88 : Entry := ⟨0x138060201400000600c,0x2951,0,0xae925214c204541⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r89 : Entry := ⟨0x1380602014000007004,0x5390,0,0x3b45a980216b270⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r90 : Entry := ⟨0x1380602014000007008,0x9520,0,0x485b4982a64b230⟩
private theorem c90 : r90.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r91 : Entry := ⟨0x1380602014040304000,0x9513,0,0x4b5b402aa649142⟩
private theorem c91 : r91.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r92 : Entry := ⟨0x1380602014080304000,0x5093,0,0x320501542d6e011⟩
private theorem c92 : r92.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r93 : Entry := ⟨0x13806020140c0104000,0x9512,0,0x4b5b402aa649a02⟩
private theorem c93 : r93.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r94 : Entry := ⟨0x13806020140c0204000,0x5092,0,0x2de508542d6e011⟩
private theorem c94 : r94.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r95 : Entry := ⟨0x13806020140c0300000,0x1945,0,0xa4c045489400929⟩
private theorem c95 : r95.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩

def block4 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block4 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block4_checked (r : Entry) (h : r ∈ block4) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
