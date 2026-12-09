module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 6 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x138060202400000101c,0x5391,0,0x3b45a910216b246⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r1 : Entry := ⟨0x138060202400000201c,0x9521,0,0x485b4912a64b206⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r2 : Entry := ⟨0x138060202400000300c,0x945,0,0xa4c063489400d95⟩
private theorem c2 : r2.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r3 : Entry := ⟨0x1380602024000003014,0x3950,0,0xae9252a0a204a88⟩
private theorem c3 : r3.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r4 : Entry := ⟨0x1380602024000003018,0x2950,0,0xae9252a0c204548⟩
private theorem c4 : r4.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r5 : Entry := ⟨0x1380602024040300010,0x5193,0,0x320501a82d6e00a⟩
private theorem c5 : r5.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r6 : Entry := ⟨0x1380602024080300010,0x9503,0,0x4b5b4046a649150⟩
private theorem c6 : r6.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r7 : Entry := ⟨0x13806020240c0100010,0x5192,0,0x2de508a82d6e00a⟩
private theorem c7 : r7.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r8 : Entry := ⟨0x13806020240c0200010,0x9502,0,0x4b5b4046a649a10⟩
private theorem c8 : r8.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r9 : Entry := ⟨0x13806020240c0300000,0x945,0,0xa4c04548940090d⟩
private theorem c9 : r9.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(6,9),(7,2)],by decide +kernel⟩
private def r10 : Entry := ⟨0x4008310080040104400,0x6712,1,0x6f500a016ac02802f2801⟩
private theorem c10 : r10.HasChecks := ⟨[(1,0),(1,4),(2,0),(3,0),(4,3),(5,2),(5,6),(5,7),(6,3),(7,4)],by decide +kernel⟩
private def r11 : Entry := ⟨0x4008310080040204400,0x2607,1,0xf28c1002aa60400726e8⟩
private theorem c11 : r11.HasChecks := ⟨[(1,0),(1,4),(2,1),(3,0),(4,3),(5,2),(5,6),(5,7),(6,3),(7,4)],by decide +kernel⟩
private def r12 : Entry := ⟨0x4008310080040304000,0x1607,0,0x57304400726e8⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(4,3),(5,2),(5,6),(5,7),(6,3),(7,4)],by decide +kernel⟩
private def r13 : Entry := ⟨0x4088000080040004400,0x6071,8,0x78420200c0b00400c2801⟩
private theorem c13 : r13.HasChecks := ⟨[(1,0),(1,4),(3,0),(4,3),(6,3),(6,7),(7,4)],by decide +kernel⟩
private def r14 : Entry := ⟨0x4088110080040104400,0x2571,0,0xea9a1000c9b42⟩
private theorem c14 : r14.HasChecks := ⟨[(1,0),(1,4),(2,0),(3,0),(4,3),(5,2),(5,6),(6,3),(6,7),(7,4)],by decide +kernel⟩
private def r15 : Entry := ⟨0x4088110080040204400,0x2570,2,0x19d29600312ce8⟩
private theorem c15 : r15.HasChecks := ⟨[(1,0),(1,4),(2,1),(3,0),(4,3),(5,2),(5,6),(6,3),(6,7),(7,4)],by decide +kernel⟩
private def r16 : Entry := ⟨0x4088110080040304000,0x5701,0,0x2b4a60403aa780⟩
private theorem c16 : r16.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(4,3),(5,2),(5,6),(6,3),(6,7),(7,4)],by decide +kernel⟩
private def r17 : Entry := ⟨0x4088210080040104400,0x1256,0,0x102e558040626a⟩
private theorem c17 : r17.HasChecks := ⟨[(1,0),(1,4),(2,0),(3,0),(4,3),(5,2),(5,7),(6,3),(6,7),(7,4)],by decide +kernel⟩
private def r18 : Entry := ⟨0x4088210080040204400,0x256,0,0x1030d08040425d⟩
private theorem c18 : r18.HasChecks := ⟨[(1,0),(1,4),(2,1),(3,0),(4,3),(5,2),(5,7),(6,3),(6,7),(7,4)],by decide +kernel⟩
private def r19 : Entry := ⟨0x4088210080040304000,0x1065,0,0x11199540202929⟩
private theorem c19 : r19.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(4,3),(5,2),(5,7),(6,3),(6,7),(7,4)],by decide +kernel⟩
private def r20 : Entry := ⟨0x802000082140200000e,0x1276,0,0x841d440013c6c⟩
private theorem c20 : r20.HasChecks := ⟨[(0,1),(0,2),(0,3),(2,5),(3,4),(3,6),(4,1),(4,7),(6,5),(7,5)],by decide +kernel⟩
private def r21 : Entry := ⟨0x802000082140200100a,0x267,0,0x14f5880013c45⟩
private theorem c21 : r21.HasChecks := ⟨[(0,1),(0,3),(1,2),(2,5),(3,4),(3,6),(4,1),(4,7),(6,5),(7,5)],by decide +kernel⟩
private def r22 : Entry := ⟨0x802000082140200100c,0x7160,2,0xbb11c00669910⟩
private theorem c22 : r22.HasChecks := ⟨[(0,2),(0,3),(1,2),(2,5),(3,4),(3,6),(4,1),(4,7),(6,5),(7,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0xa000008000000802404,0x527,4,0x2046e00022058000881d⟩
private theorem c23 : r23.HasChecks := ⟨[(0,2),(1,0),(1,3),(2,3),(5,1),(7,3),(7,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0xa000008200000002410,0x4307,5,0x2204c0022231000888c00011230⟩
private theorem c24 : r24.HasChecks := ⟨[(0,4),(1,0),(1,3),(4,5),(5,1),(7,3),(7,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0xa014000200000802414,0x1576,0,0x8a5950000c468⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(6,2),(6,4),(7,3),(7,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0xa014008000000802414,0x6574,1,0x2d842e00e42b9800c842e⟩
private theorem c26 : r26.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(5,1),(6,2),(6,4),(7,3),(7,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0xa014008200000002414,0x6372,1,0x2d063300e650b800e0233⟩
private theorem c27 : r27.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0xa014008200000800414,0x3761,0,0x29c95040219a44⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,4),(1,0),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0xa014008200000802014,0x7160,0,0x116b2a00a34448⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,4),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0xa014008200000802404,0x7406,6,0x22333018b22040419ca8⟩
private theorem c30 : r30.HasChecks := ⟨[(0,2),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0xa014008200000802410,0x267,0,0x18d528002244d⟩
private theorem c31 : r31.HasChecks := ⟨[(0,4),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0x1000000082140000000a,0x1607,6,0x86a03004190640045810⟩
private theorem c32 : r32.HasChecks := ⟨[(0,1),(0,3),(3,4),(3,6),(4,1),(4,7),(7,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x1002000082140200000e,0x7521,0,0x13b49180a0bc05⟩
private theorem c33 : r33.HasChecks := ⟨[(0,1),(0,2),(0,3),(2,5),(3,4),(3,6),(4,1),(4,7),(6,5),(7,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x1002000082140200100a,0x5270,0,0xd5a520012b460⟩
private theorem c34 : r34.HasChecks := ⟨[(0,1),(0,3),(1,2),(2,5),(3,4),(3,6),(4,1),(4,7),(6,5),(7,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x1002000082140200100c,0x517,2,0x2dad64005694b⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(0,3),(1,2),(2,5),(3,4),(3,6),(4,1),(4,7),(6,5),(7,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x12004000000000802404,0x6071,15,0x2c054400b0150400808c1⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(1,0),(1,3),(2,3),(6,2),(7,3),(7,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x12004008200000802414,0x7546,1,0x619a6603044cc0060889d⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(7,3),(7,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x12010008200000802414,0x2675,0,0xd19a34004554b⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(5,1),(6,4),(7,3),(7,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x12014000000000800014,0x4307,10,0x843030010e2040043541⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(0,4),(2,3),(6,2),(6,4),(7,3),(7,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x12014008200000002414,0x3752,0,0x2e210b802c5a0b⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x12014008200000800414,0x5371,1,0x29e78200bd55040119384⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,4),(1,0),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x12014008200000802014,0x1507,2,0x1d552c0055899⟩
private theorem c42 : r42.HasChecks := ⟨[(0,2),(0,4),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x12014008200000802404,0x7540,0,0x14a59c00b88468⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x12014008200000802410,0x725,0,0x2e0d128034640d⟩
private theorem c44 : r44.HasChecks := ⟨[(0,4),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x1800000082140200000e,0x5126,5,0x280f3880a1464e028518380c0c60e⟩
private theorem c45 : r45.HasChecks := ⟨[(0,1),(0,2),(0,3),(2,5),(3,4),(3,6),(4,1),(4,7),(7,5),(7,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x1800000082140200100a,0x5206,2,0x302ae8c0c1c6a9⟩
private theorem c46 : r46.HasChecks := ⟨[(0,1),(0,3),(1,2),(2,5),(3,4),(3,6),(4,1),(4,7),(7,5),(7,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x1800000082140200100c,0x1065,1,0xc4215b031163c80606b59⟩
private theorem c47 : r47.HasChecks := ⟨[(0,2),(0,3),(1,2),(2,5),(3,4),(3,6),(4,1),(4,7),(7,5),(7,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x18004008200000802414,0x6734,0,0x2a40ccc035019d⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(7,5),(7,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x18010008200000000410,0x1607,4,0x115031001880c00062028⟩
private theorem c49 : r49.HasChecks := ⟨[(0,4),(1,0),(4,5),(5,1),(6,4),(7,5),(7,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x18010008200000802414,0x7326,1,0x62965403065110062c233⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(5,1),(6,4),(7,5),(7,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x18014000200000000014,0x2507,10,0x8c1030018830400550c1⟩
private theorem c51 : r51.HasChecks := ⟨[(0,2),(0,4),(4,5),(6,2),(6,4),(7,5),(7,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x18014000200000802414,0x7315,1,0x70678d0311552c0706382⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(6,2),(6,4),(7,5),(7,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x18014008000000802414,0x5734,0,0x2e4089402e8173⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(5,1),(6,2),(6,4),(7,5),(7,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x18014008200000802014,0x7310,0,0x13d2c200a32300⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,4),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,5),(7,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x18014008200000802404,0x743,1,0x729173016643b802d0173⟩
private theorem c55 : r55.HasChecks := ⟨[(0,2),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,5),(7,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x18014008200000802410,0x7320,1,0x622670030311a00762230⟩
private theorem c56 : r56.HasChecks := ⟨[(0,4),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(6,4),(7,5),(7,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x18100404000000312008,0x7238,0,0x1360dc00bb006b⟩
private theorem c57 : r57.HasChecks := ⟨[(0,3),(1,3),(1,6),(2,0),(2,1),(5,0),(5,8),(6,8),(7,5),(7,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1810041000100000300c,0x1780,0,0x6e0244002e84a8⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,6),(5,2),(5,8),(6,8),(7,5),(7,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x181004100010c0300000,0x7810,0,0x153836201a306c0⟩
private theorem c59 : r59.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,6),(5,2),(5,8),(6,8),(7,5),(7,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x18102400000000302028,0x7238,0,0x1360d180bb005d⟩
private theorem c60 : r60.HasChecks := ⟨[(0,3),(0,5),(1,3),(2,0),(2,1),(5,8),(6,1),(6,8),(7,5),(7,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x1810840000000200300c,0x1780,0,0x68c244003584a8⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,5),(5,8),(6,3),(6,8),(7,5),(7,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x181084000000c2300000,0x7810,0,0x154636201b806c0⟩
private theorem c62 : r62.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,0),(3,1),(5,8),(6,3),(6,8),(7,5),(7,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x1a004000200000802414,0x1564,10,0xcc822500182274005089d⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(6,2),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x1a004008000000802000,0x2165,5,0x33008800c4068803001a200600a48⟩
private theorem c64 : r64.HasChecks := ⟨[(1,3),(2,3),(5,1),(6,2),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1a004008200000002414,0x4236,4,0xc1e302030381700a1505c⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(4,5),(5,1),(6,2),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1a004008200000800414,0x1643,0,0x1da46500c480ee⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,4),(1,0),(2,3),(4,5),(5,1),(6,2),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x1a004008200000802014,0x6401,1,0x2eb5410166a3040cd9300⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(0,4),(1,3),(2,3),(4,5),(5,1),(6,2),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1a004008200000802410,0x6402,1,0x2eb4010166a00402d9428⟩
private theorem c68 : r68.HasChecks := ⟨[(0,4),(1,0),(1,3),(2,3),(4,5),(5,1),(6,2),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x1a010000200000802414,0x6125,2,0x310c3c40cc5654⟩
private theorem c69 : r69.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x1a010008000000802414,0x5462,0,0x1548cc0629816⟩
private theorem c70 : r70.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(5,1),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x1a010008200000002000,0x4361,9,0xbb1000086b200031688000c19200⟩
private theorem c71 : r71.HasChecks := ⟨[(1,3),(4,5),(5,1),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1a010008200000800414,0x3216,0,0x28d152c0629a44⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,4),(1,0),(2,3),(4,5),(5,1),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1a010008200000802014,0x6201,0,0xaad504035a440⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,4),(1,3),(2,3),(4,5),(5,1),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1a010008200000802404,0x6204,1,0x2d0ae101681ac402d0a58⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(1,0),(1,3),(2,3),(4,5),(5,1),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x1a014000200000002414,0x3125,0,0x2e0d1b80746a0d⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(4,5),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x1a014000200000800000,0x2534,13,0x5a064002520e000cc8140⟩
private theorem c76 : r76.HasChecks := ⟨[(2,3),(4,5),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x1a014000200000802404,0x514,16,0x988a5802e4102c0948382⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(1,0),(1,3),(2,3),(4,5),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x1a014000200000802410,0x5012,0,0x2e4103409ab201⟩
private theorem c78 : r78.HasChecks := ⟨[(0,4),(1,0),(1,3),(2,3),(4,5),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x1a014008000000002414,0x3542,4,0x5a1c2e0252304c0948a1d⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(5,1),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x1a014008000000800414,0x3145,6,0xb830d6030059980b8040b⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,4),(1,0),(2,3),(5,1),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1a014008000000802014,0x5410,4,0xa3444802ec51000629880⟩
private theorem c81 : r81.HasChecks := ⟨[(0,2),(0,4),(1,3),(2,3),(5,1),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x1a014008000000802410,0x4025,0,0x180a9340cc5221⟩
private theorem c82 : r82.HasChecks := ⟨[(0,4),(1,0),(1,3),(2,3),(5,1),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x1a014008200000002014,0x321,4,0x519846026a48180972205⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(0,4),(1,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1a014008200000002404,0x4230,6,0x3506b00028ccc00622068⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(1,0),(1,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x1a014008200000800404,0x134,0,0x2520ea8076018d⟩
private theorem c85 : r85.HasChecks := ⟨[(0,2),(1,0),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x1a014008200000800410,0x1320,1,0xc0c658004451c00ccc218⟩
private theorem c86 : r86.HasChecks := ⟨[(0,4),(1,0),(2,3),(4,5),(5,1),(6,2),(6,4),(7,3),(7,5),(7,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x200180600000000302088,0x6235,0,0x12200dc0254005d⟩
private theorem c87 : r87.HasChecks := ⟨[(0,3),(0,7),(1,3),(2,0),(2,1),(5,7),(5,8),(6,7),(6,8),(8,1)],by decide +kernel⟩
private def r88 : Entry := ⟨0x80018060000000800300c,0x6510,7,0x169611005ac8440⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(5,7),(5,8),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r89 : Entry := ⟨0x8001806000000c8300000,0x6510,7,0x169633005ac8cc0⟩
private theorem c89 : r89.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(5,7),(5,8),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r90 : Entry := ⟨0x800180e0200000800301c,0x9461,0,0x4a93640e9221500⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r91 : Entry := ⟨0x800180e0200000800700c,0x9460,0,0x4a9364629221500⟩
private theorem c91 : r91.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r92 : Entry := ⟨0x800180e020000c8300010,0x9461,0,0x4a935b129221780⟩
private theorem c92 : r92.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r93 : Entry := ⟨0x800180e020000c8304000,0x9460,0,0x4a935b829221780⟩
private theorem c93 : r93.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r94 : Entry := ⟨0x800180e0201000800300c,0x1946,0,0xa4885c4898004a9⟩
private theorem c94 : r94.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩
private def r95 : Entry := ⟨0x800180e0201000800500c,0x3961,0,0xb59252149804a81⟩
private theorem c95 : r95.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(6,8),(8,3)],by decide +kernel⟩

def block5 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block5 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block5_checked (r : Entry) (h : r ∈ block5) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
