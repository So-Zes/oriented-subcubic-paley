module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 1 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x300c,0x3210,12,0x12200000240⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3)],by decide +kernel⟩
private def r1 : Entry := ⟨0xc0300000,0x1032,12,0x8480000009⟩
private theorem c1 : r1.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1)],by decide +kernel⟩
private def r2 : Entry := ⟨0x400004408,0x413,3,0x10074000200b⟩
private theorem c2 : r2.HasChecks := ⟨[(0,3),(1,0),(1,4),(3,4)],by decide +kernel⟩
private def r3 : Entry := ⟨0x802100008,0x523,3,0x803140010043⟩
private theorem c3 : r3.HasChecks := ⟨[(0,3),(2,0),(2,5),(3,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0x842000004,0x532,3,0x818140010203⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(2,5),(3,0),(3,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0xc02104408,0x1524,1,0x18c5d000429cc0008c1c⟩
private theorem c5 : r5.HasChecks := ⟨[(0,3),(1,0),(1,4),(2,0),(2,5),(3,4),(3,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0xc02204408,0x524,18,0xa1bb80010a5c⟩
private theorem c6 : r6.HasChecks := ⟨[(0,3),(1,0),(1,4),(2,1),(2,5),(3,4),(3,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0xc02304008,0x451,6,0x1a3800003060c0001d42⟩
private theorem c7 : r7.HasChecks := ⟨[(0,3),(1,4),(2,0),(2,1),(2,5),(3,4),(3,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0x10000005004,0x4210,3,0x144600003088⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(1,2),(1,4),(4,0)],by decide +kernel⟩
private def r9 : Entry := ⟨0x10000006008,0x4310,3,0x160600003408⟩
private theorem c9 : r9.HasChecks := ⟨[(0,3),(1,3),(1,4),(4,0)],by decide +kernel⟩
private def r10 : Entry := ⟨0x10000304000,0x1024,3,0x3b0000005a⟩
private theorem c10 : r10.HasChecks := ⟨[(1,4),(2,0),(2,1),(4,0)],by decide +kernel⟩
private def r11 : Entry := ⟨0x100c0004000,0x1034,3,0x18b0000021a⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(3,0),(3,1),(4,0)],by decide +kernel⟩
private def r12 : Entry := ⟨0x20000001014,0x4201,3,0x1440c0003081⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,4),(1,2),(4,1)],by decide +kernel⟩
private def r13 : Entry := ⟨0x20000002018,0x4301,3,0x1600c0003401⟩
private theorem c13 : r13.HasChecks := ⟨[(0,3),(0,4),(1,3),(4,1)],by decide +kernel⟩
private def r14 : Entry := ⟨0x20000300010,0x124,3,0x3940000053⟩
private theorem c14 : r14.HasChecks := ⟨[(0,4),(2,0),(2,1),(4,1)],by decide +kernel⟩
private def r15 : Entry := ⟨0x200c0000010,0x134,3,0x18940000213⟩
private theorem c15 : r15.HasChecks := ⟨[(0,4),(3,0),(3,1),(4,1)],by decide +kernel⟩
private def r16 : Entry := ⟨0x20400000408,0x143,14,0x40580001013⟩
private theorem c16 : r16.HasChecks := ⟨[(0,3),(1,0),(3,4),(4,1)],by decide +kernel⟩
private def r17 : Entry := ⟨0x80040004002,0x3410,14,0xb0200002608⟩
private theorem c17 : r17.HasChecks := ⟨[(0,1),(1,4),(3,0),(4,3)],by decide +kernel⟩
private def r18 : Entry := ⟨0x80842004006,0x2415,1,0x3ace00009e300001ac6⟩
private theorem c18 : r18.HasChecks := ⟨[(0,1),(0,2),(1,4),(2,5),(3,0),(3,5),(4,3)],by decide +kernel⟩
private def r19 : Entry := ⟨0x80842204002,0x4502,13,0x2142300038044000dc08⟩
private theorem c19 : r19.HasChecks := ⟨[(0,1),(1,4),(2,1),(2,5),(3,0),(3,5),(4,3)],by decide +kernel⟩
private def r20 : Entry := ⟨0x80842204004,0x451,20,0x195840002a6140001ac6⟩
private theorem c20 : r20.HasChecks := ⟨[(0,2),(1,4),(2,1),(2,5),(3,0),(3,5),(4,3)],by decide +kernel⟩
private def r21 : Entry := ⟨0xa0040000002,0x3140,3,0xe8800001610⟩
private theorem c21 : r21.HasChecks := ⟨[(0,1),(3,0),(4,1),(4,3)],by decide +kernel⟩
private def r22 : Entry := ⟨0x200002000014,0x542,11,0x440180008003⟩
private theorem c22 : r22.HasChecks := ⟨[(0,2),(0,4),(2,5),(4,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0x20000200301c,0x1534,4,0x20236000200cc000802b⟩
private theorem c23 : r23.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,5),(4,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0x200002005000,0x1542,11,0x440c00008018⟩
private theorem c24 : r24.HasChecks := ⟨[(1,2),(1,4),(2,5),(4,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0x20000200700c,0x534,4,0x2023600020078000801d⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,5),(4,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0x200002100010,0x524,3,0x803140010043⟩
private theorem c26 : r26.HasChecks := ⟨[(0,4),(2,0),(2,5),(4,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0x200002204000,0x1524,3,0x803a00010058⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,1),(2,5),(4,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0x2000c2300010,0x4153,8,0x1e052000300280003189⟩
private theorem c28 : r28.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,5),(3,0),(3,1),(4,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0x2000c2304000,0x4053,8,0x1e052000300440003189⟩
private theorem c29 : r29.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,5),(3,0),(3,1),(4,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0x200402104408,0x5231,2,0x31e04001a284⟩
private theorem c30 : r30.HasChecks := ⟨[(0,3),(1,0),(1,4),(2,0),(2,5),(3,4),(4,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0x200402204408,0x5320,10,0x222e80007a1a0001e468⟩
private theorem c31 : r31.HasChecks := ⟨[(0,3),(1,0),(1,4),(2,1),(2,5),(3,4),(4,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0x200402304008,0x1350,16,0x1a380000316600003350⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,4),(2,0),(2,1),(2,5),(3,4),(4,5)],by decide +kernel⟩
private def r33 : Entry := ⟨0x200800000018,0x543,11,0x440180008003⟩
private theorem c33 : r33.HasChecks := ⟨[(0,3),(0,4),(3,5),(4,5)],by decide +kernel⟩
private def r34 : Entry := ⟨0x20080000301c,0x1524,4,0x20076000200cc000802b⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,5),(4,5)],by decide +kernel⟩
private def r35 : Entry := ⟨0x200800006000,0x1543,11,0x440c00008018⟩
private theorem c35 : r35.HasChecks := ⟨[(1,3),(1,4),(3,5),(4,5)],by decide +kernel⟩
private def r36 : Entry := ⟨0x20080000700c,0x524,4,0x2007600020078000801d⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,5),(4,5)],by decide +kernel⟩
private def r37 : Entry := ⟨0x200802104408,0x1243,8,0x230b300044194001005d⟩
private theorem c37 : r37.HasChecks := ⟨[(0,3),(1,0),(1,4),(2,0),(2,5),(3,5),(4,5)],by decide +kernel⟩
private def r38 : Entry := ⟨0x200802204408,0x2340,17,0x2b33000044dc00010370⟩
private theorem c38 : r38.HasChecks := ⟨[(0,3),(1,0),(1,4),(2,1),(2,5),(3,5),(4,5)],by decide +kernel⟩
private def r39 : Entry := ⟨0x200802304008,0x3401,5,0x3060c0019581000656000011340⟩
private theorem c39 : r39.HasChecks := ⟨[(0,3),(1,4),(2,0),(2,1),(2,5),(3,5),(4,5)],by decide +kernel⟩
private def r40 : Entry := ⟨0x200840000010,0x534,3,0x818140010203⟩
private theorem c40 : r40.HasChecks := ⟨[(0,4),(3,0),(3,5),(4,5)],by decide +kernel⟩
private def r41 : Entry := ⟨0x200842004006,0x3421,17,0x298c6000469180011a06⟩
private theorem c41 : r41.HasChecks := ⟨[(0,1),(0,2),(1,4),(2,5),(3,0),(3,5),(4,5)],by decide +kernel⟩
private def r42 : Entry := ⟨0x200842204002,0x234,9,0x81ad0001026b000409680010059⟩
private theorem c42 : r42.HasChecks := ⟨[(0,1),(1,4),(2,1),(2,5),(3,0),(3,5),(4,5)],by decide +kernel⟩
private def r43 : Entry := ⟨0x200842204004,0x1043,4,0x11174000802c400200e9⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(1,4),(2,1),(2,5),(3,0),(3,5),(4,5)],by decide +kernel⟩
private def r44 : Entry := ⟨0x200880004000,0x1534,3,0x818a00010218⟩
private theorem c44 : r44.HasChecks := ⟨[(1,4),(3,1),(3,5),(4,5)],by decide +kernel⟩
private def r45 : Entry := ⟨0x2008c0300010,0x4152,8,0x1e212000300280003c09⟩
private theorem c45 : r45.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,5),(4,5)],by decide +kernel⟩
private def r46 : Entry := ⟨0x2008c0304000,0x4052,8,0x1e212000300440003c09⟩
private theorem c46 : r46.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,5),(4,5)],by decide +kernel⟩
private def r47 : Entry := ⟨0x210002000004,0x542,3,0x8c0140011003⟩
private theorem c47 : r47.HasChecks := ⟨[(0,2),(2,5),(4,0),(4,5)],by decide +kernel⟩
private def r48 : Entry := ⟨0x21000200300c,0x3514,10,0x891a00081a240010749⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,5),(4,0),(4,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0x21000200600c,0x3512,6,0x1501e00089838000c405⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,5),(4,0),(4,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0x210002007008,0x2305,1,0x66d1000196a400032f0⟩
private theorem c50 : r50.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,5),(4,0),(4,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0x210002100000,0x5042,12,0x440080008001⟩
private theorem c51 : r51.HasChecks := ⟨[(2,0),(2,5),(4,0),(4,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0x2100c2104000,0x5123,6,0x30d400064188001500a⟩
private theorem c52 : r52.HasChecks := ⟨[(1,4),(2,0),(2,5),(3,0),(3,1),(4,0),(4,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0x2100c2204000,0x3520,1,0x1e66800057160000e620⟩
private theorem c53 : r53.HasChecks := ⟨[(1,4),(2,1),(2,5),(3,0),(3,1),(4,0),(4,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0x2100c2300000,0x5143,5,0xc390001100a000400240008009⟩
private theorem c54 : r54.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,0),(3,1),(4,0),(4,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0x210800000008,0x543,3,0x8c0140011003⟩
private theorem c55 : r55.HasChecks := ⟨[(0,3),(3,5),(4,0),(4,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0x21080000300c,0x2514,10,0x891a000813240010ac9⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,5),(4,0),(4,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0x21080000500c,0x2513,6,0x1501e00088338000c085⟩
private theorem c57 : r57.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,5),(4,0),(4,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0x210800007004,0x3205,1,0x66d10001b2a40003670⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,5),(4,0),(4,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0x210840000000,0x5043,12,0x440080008001⟩
private theorem c59 : r59.HasChecks := ⟨[(3,0),(3,5),(4,0),(4,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0x210840304000,0x5132,6,0x361400064888001500a⟩
private theorem c60 : r60.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,5),(4,0),(4,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0x210880304000,0x2530,1,0x1e2e800054e60000e0e0⟩
private theorem c61 : r61.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,5),(4,0),(4,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0x2108c0300000,0x5142,5,0xd890001100a000400240008009⟩
private theorem c62 : r62.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,5),(4,0),(4,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0x220002001000,0x1542,3,0x8c0a00011018⟩
private theorem c63 : r63.HasChecks := ⟨[(1,2),(2,5),(4,1),(4,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0x22000200201c,0x2315,1,0x66ca0001963400032c6⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,5),(4,1),(4,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0x22000200300c,0x3504,10,0x891300081a240010749⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,5),(4,1),(4,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0x220002003018,0x3502,6,0x15033000898c4000c428⟩
private theorem c66 : r66.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,5),(4,1),(4,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0x220002200000,0x5142,12,0x440400008008⟩
private theorem c67 : r67.HasChecks := ⟨[(2,1),(2,5),(4,1),(4,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0x2200c2100010,0x3521,1,0x1e6450005710c000e604⟩
private theorem c68 : r68.HasChecks := ⟨[(0,4),(2,0),(2,5),(3,0),(3,1),(4,1),(4,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0x2200c2200010,0x5023,6,0x30e2000641500015011⟩
private theorem c69 : r69.HasChecks := ⟨[(0,4),(2,1),(2,5),(3,0),(3,1),(4,1),(4,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0x2200c2300000,0x5043,5,0xc3900011011000400240008009⟩
private theorem c70 : r70.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,0),(3,1),(4,1),(4,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0x22080000101c,0x3215,1,0x66ca0001b2340003646⟩
private theorem c71 : r71.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,5),(4,1),(4,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0x220800002000,0x1543,3,0x8c0a00011018⟩
private theorem c72 : r72.HasChecks := ⟨[(1,3),(3,5),(4,1),(4,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0x22080000300c,0x2504,10,0x8913000813240010ac9⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,5),(4,1),(4,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0x220800003014,0x2503,6,0x15033000883c4000c0a8⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,5),(4,1),(4,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0x220840300010,0x2531,1,0x1e2c500054e0c000e0c4⟩
private theorem c75 : r75.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,5),(4,1),(4,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0x220880000000,0x5143,12,0x440400008008⟩
private theorem c76 : r76.HasChecks := ⟨[(3,1),(3,5),(4,1),(4,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0x220880300010,0x5032,6,0x3622000648500015011⟩
private theorem c77 : r77.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,5),(4,1),(4,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0x2208c0300000,0x5042,5,0xd8900011011000400240008009⟩
private theorem c78 : r78.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,5),(4,1),(4,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0x280042004006,0x3521,0,0xa5118000ca06⟩
private theorem c79 : r79.HasChecks := ⟨[(0,1),(0,2),(1,4),(2,5),(3,0),(4,3),(4,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0x280042204002,0x532,5,0x89820000e22200038088000e011⟩
private theorem c80 : r80.HasChecks := ⟨[(0,1),(1,4),(2,1),(2,5),(3,0),(4,3),(4,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0x280042204004,0x1053,20,0x1e0a1000384a80003171⟩
private theorem c81 : r81.HasChecks := ⟨[(0,2),(1,4),(2,1),(2,5),(3,0),(4,3),(4,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0x410184100002,0x6143,10,0x10308c0030418800c1055⟩
private theorem c82 : r82.HasChecks := ⟨[(0,1),(2,0),(2,6),(3,1),(3,2),(4,0),(4,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x8200000802414,0x2543,1,0x190ee0004467000080ee⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(0,4),(1,0),(1,3),(2,3),(4,5),(5,1)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1000080000000c,0x3205,3,0x2c0c0000681⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(0,3),(3,5),(5,2)],by decide +kernel⟩
private def r85 : Entry := ⟨0x10000800003000,0x3215,3,0x2c600000688⟩
private theorem c85 : r85.HasChecks := ⟨[(1,2),(1,3),(3,5),(5,2)],by decide +kernel⟩
private def r86 : Entry := ⟨0x10000840100000,0x5032,3,0xa18100018202⟩
private theorem c86 : r86.HasChecks := ⟨[(2,0),(3,0),(3,5),(5,2)],by decide +kernel⟩
private def r87 : Entry := ⟨0x10000880200000,0x5132,3,0xa18800018210⟩
private theorem c87 : r87.HasChecks := ⟨[(2,1),(3,1),(3,5),(5,2)],by decide +kernel⟩
private def r88 : Entry := ⟨0x1001080000500c,0x3451,4,0xcc85000074080001b03⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,5),(4,0),(5,2)],by decide +kernel⟩
private def r89 : Entry := ⟨0x1001080000600c,0x5412,1,0x1b40d000ca82c0019405⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,5),(4,0),(5,2)],by decide +kernel⟩
private def r90 : Entry := ⟨0x10010800007004,0x5034,5,0x19d000102f1000403c400080a9⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,5),(4,0),(5,2)],by decide +kernel⟩
private def r91 : Entry := ⟨0x10010800007008,0x245,9,0xea300001a63000059c80000671⟩
private theorem c91 : r91.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,5),(4,0),(5,2)],by decide +kernel⟩
private def r92 : Entry := ⟨0x10010840304000,0x1543,4,0x21172000202d000080ec⟩
private theorem c92 : r92.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,5),(4,0),(5,2)],by decide +kernel⟩
private def r93 : Entry := ⟨0x10010880304000,0x4530,1,0x1b35000058ba0000b150⟩
private theorem c93 : r93.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,5),(4,0),(5,2)],by decide +kernel⟩
private def r94 : Entry := ⟨0x100108c0104000,0x4215,5,0x34640002c4b0000b10c0001645⟩
private theorem c94 : r94.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,5),(4,0),(5,2)],by decide +kernel⟩
private def r95 : Entry := ⟨0x100108c0204000,0x2054,9,0x60ca800088e9000232640000c59⟩
private theorem c95 : r95.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,5),(4,0),(5,2)],by decide +kernel⟩

def block0 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block0 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block0_checked (r : Entry) (h : r ∈ block0) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
