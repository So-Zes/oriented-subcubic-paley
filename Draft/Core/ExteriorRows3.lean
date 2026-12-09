module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 4 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x5000080000500c,0x4310,6,0x185180002e220002a280⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,5),(5,2),(5,4)],by decide +kernel⟩
private def r1 : Entry := ⟨0x5000080000600c,0x412,1,0x33a0b000a98380031803⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,5),(5,2),(5,4)],by decide +kernel⟩
private def r2 : Entry := ⟨0x50000840304000,0x431,6,0x2a78000050e0c0021142⟩
private theorem c2 : r2.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,5),(5,2),(5,4)],by decide +kernel⟩
private def r3 : Entry := ⟨0x50000880300010,0x1430,6,0x2a78000050e600021150⟩
private theorem c3 : r3.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,5),(5,2),(5,4)],by decide +kernel⟩
private def r4 : Entry := ⟨0x500008c0104000,0x1024,1,0x3045b000c29c80018c19⟩
private theorem c4 : r4.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,5),(5,2),(5,4)],by decide +kernel⟩
private def r5 : Entry := ⟨0x500008c0200010,0x124,1,0x3045b000c29580018c0b⟩
private theorem c5 : r5.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,5),(5,2),(5,4)],by decide +kernel⟩
private def r6 : Entry := ⟨0x50010000000004,0x4250,3,0x74400000b080⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r7 : Entry := ⟨0x5001000000300c,0x3415,6,0x211b00011a240001485⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r8 : Entry := ⟨0x5001000000600c,0x5312,1,0x1d60e000cd034001c206⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r9 : Entry := ⟨0x50010000007008,0x235,8,0x268e000089100001073⟩
private theorem c9 : r9.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r10 : Entry := ⟨0x50010000100000,0x5042,11,0xc40080018001⟩
private theorem c10 : r10.HasChecks := ⟨[(2,0),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r11 : Entry := ⟨0x500100c0104000,0x3251,1,0xa6c40002b20c0001645⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r12 : Entry := ⟨0x500100c0204000,0x5023,8,0x310e200098144001c011⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r13 : Entry := ⟨0x500100c0300000,0x5143,4,0x31022000c00240028009⟩
private theorem c13 : r13.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r14 : Entry := ⟨0x50010800003004,0x4301,4,0x2e88100058c00001d300⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(1,2),(1,3),(3,5),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r15 : Entry := ⟨0x50010800003008,0x241,5,0x4cc000031842000c21080030441⟩
private theorem c15 : r15.HasChecks := ⟨[(0,3),(1,2),(1,3),(3,5),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r16 : Entry := ⟨0x50010800005008,0x1302,1,0x28619000610c4001d218⟩
private theorem c16 : r16.HasChecks := ⟨[(0,3),(1,2),(1,4),(3,5),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r17 : Entry := ⟨0x50010800006004,0x312,1,0x2a60b00075038002a203⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(1,3),(1,4),(3,5),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r18 : Entry := ⟨0x50010840204000,0x132,10,0x2a60c000b888c002e213⟩
private theorem c18 : r18.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,5),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r19 : Entry := ⟨0x50010880104000,0x2103,4,0x161a10004c620000b148⟩
private theorem c19 : r19.HasChecks := ⟨[(1,4),(2,0),(3,1),(3,5),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r20 : Entry := ⟨0x50010880300000,0x4103,8,0x26053000504240013188⟩
private theorem c20 : r20.HasChecks := ⟨[(2,0),(2,1),(3,1),(3,5),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r21 : Entry := ⟨0x500108c0200000,0x2014,13,0x3045c000a26240018d41⟩
private theorem c21 : r21.HasChecks := ⟨[(2,1),(3,0),(3,1),(3,5),(4,0),(5,2),(5,4)],by decide +kernel⟩
private def r22 : Entry := ⟨0x50020000001000,0x4251,3,0x74400000b080⟩
private theorem c22 : r22.HasChecks := ⟨[(1,2),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r23 : Entry := ⟨0x5002000000201c,0x1235,8,0x26b100008980000105e⟩
private theorem c23 : r23.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r24 : Entry := ⟨0x5002000000300c,0x3405,6,0x211b00011a2400014a8⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r25 : Entry := ⟨0x50020000003018,0x5302,1,0x1d631000cd0a4001c230⟩
private theorem c25 : r25.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r26 : Entry := ⟨0x50020000200000,0x5142,11,0xc40400018008⟩
private theorem c26 : r26.HasChecks := ⟨[(2,1),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r27 : Entry := ⟨0x500200c0100010,0x5123,8,0x310d400098128001c00a⟩
private theorem c27 : r27.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r28 : Entry := ⟨0x500200c0200010,0x3250,1,0xa6e00002b2600001668⟩
private theorem c28 : r28.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r29 : Entry := ⟨0x500200c0300000,0x5043,4,0x31014000c00240028009⟩
private theorem c29 : r29.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r30 : Entry := ⟨0x50020400001408,0x3205,5,0x444c0004471000111c00002270⟩
private theorem c30 : r30.HasChecks := ⟨[(0,3),(1,0),(1,2),(3,4),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r31 : Entry := ⟨0x50020400100408,0x1253,1,0xa0dd000282cc000105d⟩
private theorem c31 : r31.HasChecks := ⟨[(0,3),(1,0),(2,0),(3,4),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r32 : Entry := ⟨0x50020400101008,0x1053,19,0xa1660002857800010ab⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,2),(2,0),(3,4),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r33 : Entry := ⟨0x5002080000100c,0x4310,4,0x2e88800058c00001d300⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(1,2),(3,5),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r34 : Entry := ⟨0x50020800001018,0x1302,1,0x2a619000750c4002a218⟩
private theorem c34 : r34.HasChecks := ⟨[(0,3),(0,4),(1,2),(3,5),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r35 : Entry := ⟨0x5002080000200c,0x1240,5,0x4cc000031850000c21400030448⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(0,3),(1,3),(3,5),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r36 : Entry := ⟨0x50020800002014,0x1203,1,0xa0d9000282c40021058⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,4),(1,3),(3,5),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r37 : Entry := ⟨0x50020840200010,0x2013,4,0x1618c0004c604000b141⟩
private theorem c37 : r37.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,5),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r38 : Entry := ⟨0x50020840300000,0x4013,8,0x2605a000504240013181⟩
private theorem c38 : r38.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,5),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r39 : Entry := ⟨0x50020880100010,0x1032,10,0x2a621000b8870002e21a⟩
private theorem c39 : r39.HasChecks := ⟨[(0,4),(2,0),(3,1),(3,5),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r40 : Entry := ⟨0x500208c0100000,0x2104,13,0x30463000a26240018d48⟩
private theorem c40 : r40.HasChecks := ⟨[(2,0),(3,0),(3,1),(3,5),(4,1),(5,2),(5,4)],by decide +kernel⟩
private def r41 : Entry := ⟨0x500a0040000006,0x5321,18,0xceb180025446⟩
private theorem c41 : r41.HasChecks := ⟨[(0,1),(0,2),(3,0),(4,1),(4,3),(5,2),(5,4)],by decide +kernel⟩
private def r42 : Entry := ⟨0x500a0040001002,0x2053,10,0x1d111000343d0000d0f2⟩
private theorem c42 : r42.HasChecks := ⟨[(0,1),(1,2),(3,0),(4,1),(4,3),(5,2),(5,4)],by decide +kernel⟩
private def r43 : Entry := ⟨0x500a0040001004,0x5013,17,0x26159000b8224002e081⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(1,2),(3,0),(4,1),(4,3),(5,2),(5,4)],by decide +kernel⟩
private def r44 : Entry := ⟨0x60000000000018,0x4350,12,0x290000001200⟩
private theorem c44 : r44.HasChecks := ⟨[(0,3),(0,4),(5,3),(5,4)],by decide +kernel⟩
private def r45 : Entry := ⟨0x6000000000301c,0x4251,5,0x6240c000a440000089000001240⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(5,3),(5,4)],by decide +kernel⟩
private def r46 : Entry := ⟨0x60000000006000,0x4351,12,0x290000001200⟩
private theorem c46 : r46.HasChecks := ⟨[(1,3),(1,4),(5,3),(5,4)],by decide +kernel⟩
private def r47 : Entry := ⟨0x6000000000700c,0x4250,5,0x62460000a440000089000001240⟩
private theorem c47 : r47.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(5,3),(5,4)],by decide +kernel⟩
private def r48 : Entry := ⟨0x60000002003014,0x1403,1,0x33159000a83c40031118⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,5),(5,3),(5,4)],by decide +kernel⟩
private def r49 : Entry := ⟨0x60000002003018,0x4201,6,0x188830002d404002a440⟩
private theorem c49 : r49.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,5),(5,3),(5,4)],by decide +kernel⟩
private def r50 : Entry := ⟨0x6000000200500c,0x413,1,0x3314b000a83380031103⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,5),(5,3),(5,4)],by decide +kernel⟩
private def r51 : Entry := ⟨0x6000000200600c,0x4210,6,0x188980002d420002a440⟩
private theorem c51 : r51.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,5),(5,3),(5,4)],by decide +kernel⟩
private def r52 : Entry := ⟨0x60000040000010,0x3450,3,0x72800000a600⟩
private theorem c52 : r52.HasChecks := ⟨[(0,4),(3,0),(5,3),(5,4)],by decide +kernel⟩
private def r53 : Entry := ⟨0x60000042304000,0x1034,1,0x3029b000c0dc80018199⟩
private theorem c53 : r53.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,5),(3,0),(5,3),(5,4)],by decide +kernel⟩
private def r54 : Entry := ⟨0x60000080004000,0x3451,3,0x72800000a600⟩
private theorem c54 : r54.HasChecks := ⟨[(1,4),(3,1),(5,3),(5,4)],by decide +kernel⟩
private def r55 : Entry := ⟨0x60000082300010,0x134,1,0x3029b000c0d58001818b⟩
private theorem c55 : r55.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,5),(3,1),(5,3),(5,4)],by decide +kernel⟩
private def r56 : Entry := ⟨0x600000c0300010,0x1425,10,0x14e400010968000225d⟩
private theorem c56 : r56.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(5,3),(5,4)],by decide +kernel⟩
private def r57 : Entry := ⟨0x600000c0304000,0x425,10,0x14e40001094c000226b⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(5,3),(5,4)],by decide +kernel⟩
private def r58 : Entry := ⟨0x600000c2104000,0x421,6,0x2acc00005310c0021a02⟩
private theorem c58 : r58.HasChecks := ⟨[(1,4),(2,0),(2,5),(3,0),(3,1),(5,3),(5,4)],by decide +kernel⟩
private def r59 : Entry := ⟨0x600000c2200010,0x1420,6,0x2acc0000531600021a10⟩
private theorem c59 : r59.HasChecks := ⟨[(0,4),(2,1),(2,5),(3,0),(3,1),(5,3),(5,4)],by decide +kernel⟩
private def r60 : Entry := ⟨0x60010000000008,0x4350,3,0x76000000b400⟩
private theorem c60 : r60.HasChecks := ⟨[(0,3),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r61 : Entry := ⟨0x6001000000300c,0x2415,6,0x281b000113240001485⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r62 : Entry := ⟨0x6001000000500c,0x5213,1,0x1d0ce000cc234001c046⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r63 : Entry := ⟨0x60010000007004,0x325,8,0x24ce000089100001233⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r64 : Entry := ⟨0x60010002003004,0x341,5,0x4e1000031302000c0c080030281⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(1,2),(1,3),(2,5),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r65 : Entry := ⟨0x60010002003008,0x4201,4,0x2e5010005a100001d840⟩
private theorem c65 : r65.HasChecks := ⟨[(0,3),(1,2),(1,3),(2,5),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r66 : Entry := ⟨0x60010002005008,0x213,1,0x2a0cb00074238002a043⟩
private theorem c66 : r66.HasChecks := ⟨[(0,3),(1,2),(1,4),(2,5),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r67 : Entry := ⟨0x60010002006004,0x1203,1,0x280d9000602c4001d058⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(1,3),(1,4),(2,5),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r68 : Entry := ⟨0x60010040000000,0x5043,11,0xc40080018001⟩
private theorem c68 : r68.HasChecks := ⟨[(3,0),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r69 : Entry := ⟨0x60010040304000,0x2351,1,0xa6c40002960c00012c5⟩
private theorem c69 : r69.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r70 : Entry := ⟨0x60010042204000,0x3102,4,0x16c210004f020000ba08⟩
private theorem c70 : r70.HasChecks := ⟨[(1,4),(2,1),(2,5),(3,0),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r71 : Entry := ⟨0x60010080304000,0x5032,8,0x3162200098844001c011⟩
private theorem c71 : r71.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r72 : Entry := ⟨0x60010082104000,0x123,10,0x2a0cc000b818c002e053⟩
private theorem c72 : r72.HasChecks := ⟨[(1,4),(2,0),(2,5),(3,1),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r73 : Entry := ⟨0x60010082300000,0x3014,13,0x3029c000a34240018b81⟩
private theorem c73 : r73.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,1),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r74 : Entry := ⟨0x600100c0300000,0x5142,4,0x31022000c00240028009⟩
private theorem c74 : r74.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r75 : Entry := ⟨0x600100c2200000,0x4102,8,0x26213000520240013c08⟩
private theorem c75 : r75.HasChecks := ⟨[(2,1),(2,5),(3,0),(3,1),(4,0),(5,3),(5,4)],by decide +kernel⟩
private def r76 : Entry := ⟨0x6002000000101c,0x1325,8,0x24f100008980000121e⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r77 : Entry := ⟨0x60020000002000,0x4351,3,0x76000000b400⟩
private theorem c77 : r77.HasChecks := ⟨[(1,3),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r78 : Entry := ⟨0x6002000000300c,0x2405,6,0x281b0001132400014a8⟩
private theorem c78 : r78.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r79 : Entry := ⟨0x60020000003014,0x5203,1,0x1d0f1000cc2a4001c070⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r80 : Entry := ⟨0x6002000200100c,0x1340,5,0x4e1000031310000c0c400030288⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,3),(1,2),(2,5),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r81 : Entry := ⟨0x60020002001018,0x1302,1,0xa619000290c40021218⟩
private theorem c81 : r81.HasChecks := ⟨[(0,3),(0,4),(1,2),(2,5),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r82 : Entry := ⟨0x6002000200200c,0x4210,4,0x2e5080005a100001d840⟩
private theorem c82 : r82.HasChecks := ⟨[(0,2),(0,3),(1,3),(2,5),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r83 : Entry := ⟨0x60020002002014,0x1203,1,0x2a0d9000742c4002a058⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(0,4),(1,3),(2,5),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r84 : Entry := ⟨0x60020040300010,0x5132,8,0x3161400098828001c00a⟩
private theorem c84 : r84.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r85 : Entry := ⟨0x60020042200010,0x1023,10,0x2a0e1000b8170002e05a⟩
private theorem c85 : r85.HasChecks := ⟨[(0,4),(2,1),(2,5),(3,0),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r86 : Entry := ⟨0x60020042300000,0x3104,13,0x302a3000a34240018b88⟩
private theorem c86 : r86.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,0),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r87 : Entry := ⟨0x60020080000000,0x5143,11,0xc40400018008⟩
private theorem c87 : r87.HasChecks := ⟨[(3,1),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r88 : Entry := ⟨0x60020080300010,0x2350,1,0xa6e00002966000012e8⟩
private theorem c88 : r88.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r89 : Entry := ⟨0x60020082100010,0x3012,4,0x16c0c0004f004000ba01⟩
private theorem c89 : r89.HasChecks := ⟨[(0,4),(2,0),(2,5),(3,1),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r90 : Entry := ⟨0x600200c0300000,0x5042,4,0x31014000c00240028009⟩
private theorem c90 : r90.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r91 : Entry := ⟨0x600200c2100000,0x4012,8,0x2621a000520240013c01⟩
private theorem c91 : r91.HasChecks := ⟨[(2,0),(2,5),(3,0),(3,1),(4,1),(5,3),(5,4)],by decide +kernel⟩
private def r92 : Entry := ⟨0x70020000001408,0x3042,2,0xcc8b8003162a⟩
private theorem c92 : r92.HasChecks := ⟨[(0,3),(1,0),(1,2),(4,1),(5,2),(5,3),(5,4)],by decide +kernel⟩
private def r93 : Entry := ⟨0x70020000100408,0x2134,16,0x3060a000c0b50002808b⟩
private theorem c93 : r93.HasChecks := ⟨[(0,3),(1,0),(2,0),(4,1),(5,2),(5,3),(5,4)],by decide +kernel⟩
private def r94 : Entry := ⟨0x70020000101008,0x1340,9,0x2d5800021358000c4b4000302c8⟩
private theorem c94 : r94.HasChecks := ⟨[(0,3),(1,2),(2,0),(4,1),(5,2),(5,3),(5,4)],by decide +kernel⟩
private def r95 : Entry := ⟨0x70020040000006,0x3124,6,0x300d1000c1980002840e⟩
private theorem c95 : r95.HasChecks := ⟨[(0,1),(0,2),(3,0),(4,1),(5,2),(5,3),(5,4)],by decide +kernel⟩

def block3 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block3 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block3_checked (r : Entry) (h : r ∈ block3) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
