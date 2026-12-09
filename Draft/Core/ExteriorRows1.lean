module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 2 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x1002080000101c,0x5134,5,0x199800102ce00040338000808d⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,5),(4,1),(5,2)],by decide +kernel⟩
private def r1 : Entry := ⟨0x1002080000201c,0x1245,9,0xea840001a5c00005958000064e⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,5),(4,1),(5,2)],by decide +kernel⟩
private def r2 : Entry := ⟨0x10020800003014,0x3450,4,0xcca8000074400001b18⟩
private theorem c2 : r2.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,5),(4,1),(5,2)],by decide +kernel⟩
private def r3 : Entry := ⟨0x10020800003018,0x5402,1,0x1b429000ca8640019428⟩
private theorem c3 : r3.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,5),(4,1),(5,2)],by decide +kernel⟩
private def r4 : Entry := ⟨0x10020840300010,0x4531,1,0x1b34200058b14000b142⟩
private theorem c4 : r4.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,5),(4,1),(5,2)],by decide +kernel⟩
private def r5 : Entry := ⟨0x10020880300010,0x543,4,0x211560002029800080e5⟩
private theorem c5 : r5.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,5),(4,1),(5,2)],by decide +kernel⟩
private def r6 : Entry := ⟨0x100208c0100010,0x2154,9,0x60c5400088cd0002322c0000c4b⟩
private theorem c6 : r6.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,5),(4,1),(5,2)],by decide +kernel⟩
private def r7 : Entry := ⟨0x100208c0200010,0x4205,5,0x342c0002c590000b1600001668⟩
private theorem c7 : r7.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,5),(4,1),(5,2)],by decide +kernel⟩
private def r8 : Entry := ⟨0x10200000000014,0x4205,3,0x1440c0003081⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,4),(4,5),(5,2)],by decide +kernel⟩
private def r9 : Entry := ⟨0x1020000000301c,0x1543,1,0x1901e000443d8000815b⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(4,5),(5,2)],by decide +kernel⟩
private def r10 : Entry := ⟨0x10200000005000,0x4215,3,0x144600003088⟩
private theorem c10 : r10.HasChecks := ⟨[(1,2),(1,4),(4,5),(5,2)],by decide +kernel⟩
private def r11 : Entry := ⟨0x1020000000700c,0x543,1,0x19033000443d8000815b⟩
private theorem c11 : r11.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(4,5),(5,2)],by decide +kernel⟩
private def r12 : Entry := ⟨0x10200000100010,0x2540,14,0x4460000110c0⟩
private theorem c12 : r12.HasChecks := ⟨[(0,4),(2,0),(4,5),(5,2)],by decide +kernel⟩
private def r13 : Entry := ⟨0x10200000204000,0x2541,14,0x4460000110c0⟩
private theorem c13 : r13.HasChecks := ⟨[(1,4),(2,1),(4,5),(5,2)],by decide +kernel⟩
private def r14 : Entry := ⟨0x102000c0300010,0x4135,1,0x325a000189480003109⟩
private theorem c14 : r14.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(4,5),(5,2)],by decide +kernel⟩
private def r15 : Entry := ⟨0x102000c0304000,0x4035,1,0x3253000189480003109⟩
private theorem c15 : r15.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(4,5),(5,2)],by decide +kernel⟩
private def r16 : Entry := ⟨0x10200800003014,0x3410,15,0x2c688000a5a200019500⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,5),(4,5),(5,2)],by decide +kernel⟩
private def r17 : Entry := ⟨0x10200800003018,0x2410,6,0x32818000d13200029280⟩
private theorem c17 : r17.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,5),(4,5),(5,2)],by decide +kernel⟩
private def r18 : Entry := ⟨0x1020080000500c,0x3401,15,0x2c681000a5a040019500⟩
private theorem c18 : r18.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,5),(4,5),(5,2)],by decide +kernel⟩
private def r19 : Entry := ⟨0x1020080000600c,0x2401,6,0x32803000d13040029280⟩
private theorem c19 : r19.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,5),(4,5),(5,2)],by decide +kernel⟩
private def r20 : Entry := ⟨0x10200840304000,0x4013,5,0x202700022189000886040011181⟩
private theorem c20 : r20.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,5),(4,5),(5,2)],by decide +kernel⟩
private def r21 : Entry := ⟨0x10200880300010,0x4103,5,0x2028c0022189000886200011188⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,5),(4,5),(5,2)],by decide +kernel⟩
private def r22 : Entry := ⟨0x102008c0104000,0x4012,9,0xb0868002b8090006b0240019c01⟩
private theorem c22 : r22.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,5),(4,5),(5,2)],by decide +kernel⟩
private def r23 : Entry := ⟨0x102008c0200010,0x4102,9,0xb084c002b8090006b0240019c08⟩
private theorem c23 : r23.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,5),(4,5),(5,2)],by decide +kernel⟩
private def r24 : Entry := ⟨0x10210000000004,0x4250,11,0x382000003040⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r25 : Entry := ⟨0x1021000000300c,0x4351,4,0xe880000189000005240⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r26 : Entry := ⟨0x1021000000600c,0x5321,8,0x344c100088910001a206⟩
private theorem c26 : r26.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r27 : Entry := ⟨0x10210000007008,0x5320,13,0xe8d0000d4980002b230⟩
private theorem c27 : r27.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r28 : Entry := ⟨0x10210000100000,0x5042,3,0xac0100019002⟩
private theorem c28 : r28.HasChecks := ⟨[(2,0),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r29 : Entry := ⟨0x102100c0104000,0x5123,4,0x35062000c8030002b00c⟩
private theorem c29 : r29.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r30 : Entry := ⟨0x102100c0204000,0x2053,5,0x68030000e0a1000182840006051⟩
private theorem c30 : r30.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r31 : Entry := ⟨0x102100c0300000,0x1534,6,0x106c4000809680008152⟩
private theorem c31 : r31.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r32 : Entry := ⟨0x10210800003004,0x1043,1,0x1111b000443c80008159⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(1,2),(1,3),(3,5),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r33 : Entry := ⟨0x10210800003008,0x4201,8,0xe883000d11040023440⟩
private theorem c33 : r33.HasChecks := ⟨[(0,3),(1,2),(1,3),(3,5),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r34 : Entry := ⟨0x10210800005008,0x2310,10,0x15318000d632000354c8⟩
private theorem c34 : r34.HasChecks := ⟨[(0,3),(1,2),(1,4),(3,5),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r35 : Entry := ⟨0x10210800006004,0x321,4,0x32846000688180019205⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(1,3),(1,4),(3,5),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r36 : Entry := ⟨0x10210840204000,0x3120,1,0x56580000f140002b608⟩
private theorem c36 : r36.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,5),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r37 : Entry := ⟨0x10210880104000,0x2130,1,0x152d8000ace4000150c8⟩
private theorem c37 : r37.HasChecks := ⟨[(1,4),(2,0),(3,1),(3,5),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r38 : Entry := ⟨0x10210880300000,0x3041,1,0x29783000675080020781⟩
private theorem c38 : r38.HasChecks := ⟨[(2,0),(2,1),(3,1),(3,5),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r39 : Entry := ⟨0x102108c0200000,0x2014,8,0x1039a000404240008cc1⟩
private theorem c39 : r39.HasChecks := ⟨[(2,1),(3,0),(3,1),(3,5),(4,0),(4,5),(5,2)],by decide +kernel⟩
private def r40 : Entry := ⟨0x10220000001000,0x4251,11,0x382000003040⟩
private theorem c40 : r40.HasChecks := ⟨[(1,2),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r41 : Entry := ⟨0x1022000000201c,0x5321,13,0xe8c2000d4910002b206⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r42 : Entry := ⟨0x1022000000300c,0x4350,4,0xe880000189000005240⟩
private theorem c42 : r42.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r43 : Entry := ⟨0x10220000003018,0x5320,8,0x344c800088980001a230⟩
private theorem c43 : r43.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r44 : Entry := ⟨0x10220000200000,0x5142,3,0xac0800019010⟩
private theorem c44 : r44.HasChecks := ⟨[(2,1),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r45 : Entry := ⟨0x102200c0100010,0x2153,5,0x68084000e08c00018230000604a⟩
private theorem c45 : r45.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r46 : Entry := ⟨0x102200c0200010,0x5023,4,0x35054000c8084002b021⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r47 : Entry := ⟨0x102200c0300000,0x534,6,0x106e00008094c0008152⟩
private theorem c47 : r47.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r48 : Entry := ⟨0x1022080000100c,0x143,1,0x1111b00044358000814b⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(1,2),(3,5),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r49 : Entry := ⟨0x10220800001018,0x1320,4,0x32870000688c00019228⟩
private theorem c49 : r49.HasChecks := ⟨[(0,3),(0,4),(1,2),(3,5),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r50 : Entry := ⟨0x1022080000200c,0x4210,8,0xe898000d11200023440⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,3),(1,3),(3,5),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r51 : Entry := ⟨0x10220800002014,0x2301,10,0x15303000d630400354c1⟩
private theorem c51 : r51.HasChecks := ⟨[(0,2),(0,4),(1,3),(3,5),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r52 : Entry := ⟨0x10220840200010,0x2031,1,0x152c3000ace0800150c1⟩
private theorem c52 : r52.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,5),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r53 : Entry := ⟨0x10220840300000,0x3140,1,0x29798000675400020788⟩
private theorem c53 : r53.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,5),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r54 : Entry := ⟨0x10220880100010,0x3021,1,0x56430000f108002b601⟩
private theorem c54 : r54.HasChecks := ⟨[(0,4),(2,0),(3,1),(3,5),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r55 : Entry := ⟨0x102208c0100000,0x2104,8,0x10393000404240008cc8⟩
private theorem c55 : r55.HasChecks := ⟨[(2,0),(3,0),(3,1),(3,5),(4,1),(4,5),(5,2)],by decide +kernel⟩
private def r56 : Entry := ⟨0x2000000200000c,0x2305,3,0x250c00004c1⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(2,5),(5,3)],by decide +kernel⟩
private def r57 : Entry := ⟨0x20000002003000,0x2315,3,0x256000004c8⟩
private theorem c57 : r57.HasChecks := ⟨[(1,2),(1,3),(2,5),(5,3)],by decide +kernel⟩
private def r58 : Entry := ⟨0x20000042100000,0x5023,3,0xa03100018042⟩
private theorem c58 : r58.HasChecks := ⟨[(2,0),(2,5),(3,0),(5,3)],by decide +kernel⟩
private def r59 : Entry := ⟨0x20000082200000,0x5123,3,0xa03800018050⟩
private theorem c59 : r59.HasChecks := ⟨[(2,1),(2,5),(3,1),(5,3)],by decide +kernel⟩
private def r60 : Entry := ⟨0x2001000200500c,0x5413,1,0x1b08d000c852c0019085⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,5),(4,0),(5,3)],by decide +kernel⟩
private def r61 : Entry := ⟨0x2001000200600c,0x2451,4,0xc585000066080001943⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,5),(4,0),(5,3)],by decide +kernel⟩
private def r62 : Entry := ⟨0x20010002007004,0x345,9,0xd530000136300004bc800002f1⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,5),(4,0),(5,3)],by decide +kernel⟩
private def r63 : Entry := ⟨0x20010002007008,0x5024,5,0xbd00010671000418c40008429⟩
private theorem c63 : r63.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,5),(4,0),(5,3)],by decide +kernel⟩
private def r64 : Entry := ⟨0x20010042304000,0x4315,5,0x2664000238b00008e0c00012c5⟩
private theorem c64 : r64.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,5),(3,0),(4,0),(5,3)],by decide +kernel⟩
private def r65 : Entry := ⟨0x20010082304000,0x3054,9,0x621a80008729000216640000399⟩
private theorem c65 : r65.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,5),(3,1),(4,0),(5,3)],by decide +kernel⟩
private def r66 : Entry := ⟨0x200100c2104000,0x1542,4,0x21a32000210d0000862c⟩
private theorem c66 : r66.HasChecks := ⟨[(1,4),(2,0),(2,5),(3,0),(3,1),(4,0),(5,3)],by decide +kernel⟩
private def r67 : Entry := ⟨0x200100c2204000,0x4520,1,0x1ba50000599a0000ba10⟩
private theorem c67 : r67.HasChecks := ⟨[(1,4),(2,1),(2,5),(3,0),(3,1),(4,0),(5,3)],by decide +kernel⟩
private def r68 : Entry := ⟨0x2002000200101c,0x1345,9,0xd584000135c00004b5800002ce⟩
private theorem c68 : r68.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,5),(4,1),(5,3)],by decide +kernel⟩
private def r69 : Entry := ⟨0x2002000200201c,0x5124,5,0xb98001064e00041838000840d⟩
private theorem c69 : r69.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,5),(4,1),(5,3)],by decide +kernel⟩
private def r70 : Entry := ⟨0x20020002003014,0x5403,1,0x1b0a9000c856400190a8⟩
private theorem c70 : r70.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,5),(4,1),(5,3)],by decide +kernel⟩
private def r71 : Entry := ⟨0x20020002003018,0x2450,4,0xc5a8000066400001958⟩
private theorem c71 : r71.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,5),(4,1),(5,3)],by decide +kernel⟩
private def r72 : Entry := ⟨0x20020042300010,0x3154,9,0x62154000870d0002162c000038b⟩
private theorem c72 : r72.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,5),(3,0),(4,1),(5,3)],by decide +kernel⟩
private def r73 : Entry := ⟨0x20020082300010,0x4305,5,0x262c000239900008e6000012e8⟩
private theorem c73 : r73.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,5),(3,1),(4,1),(5,3)],by decide +kernel⟩
private def r74 : Entry := ⟨0x200200c2100010,0x4521,1,0x1ba4200059914000ba02⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,0),(2,5),(3,0),(3,1),(4,1),(5,3)],by decide +kernel⟩
private def r75 : Entry := ⟨0x200200c2200010,0x542,4,0x21a16000210980008625⟩
private theorem c75 : r75.HasChecks := ⟨[(0,4),(2,1),(2,5),(3,0),(3,1),(4,1),(5,3)],by decide +kernel⟩
private def r76 : Entry := ⟨0x20200000000018,0x4305,3,0x1600c0003401⟩
private theorem c76 : r76.HasChecks := ⟨[(0,3),(0,4),(4,5),(5,3)],by decide +kernel⟩
private def r77 : Entry := ⟨0x2020000000301c,0x1542,1,0x1901e000458d80008a1b⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(4,5),(5,3)],by decide +kernel⟩
private def r78 : Entry := ⟨0x20200000006000,0x4315,3,0x160600003408⟩
private theorem c78 : r78.HasChecks := ⟨[(1,3),(1,4),(4,5),(5,3)],by decide +kernel⟩
private def r79 : Entry := ⟨0x2020000000700c,0x542,1,0x19033000458d80008a1b⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(4,5),(5,3)],by decide +kernel⟩
private def r80 : Entry := ⟨0x20200002003014,0x3410,6,0x32118000d1a200029440⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,5),(4,5),(5,3)],by decide +kernel⟩
private def r81 : Entry := ⟨0x20200002003018,0x2410,15,0x2c4c8000a53200019880⟩
private theorem c81 : r81.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,5),(4,5),(5,3)],by decide +kernel⟩
private def r82 : Entry := ⟨0x2020000200500c,0x3401,6,0x32103000d1a040029440⟩
private theorem c82 : r82.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,5),(4,5),(5,3)],by decide +kernel⟩
private def r83 : Entry := ⟨0x2020000200600c,0x2401,15,0x2c4c1000a53040019880⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,5),(4,5),(5,3)],by decide +kernel⟩
private def r84 : Entry := ⟨0x20200040000010,0x3540,14,0x470000011600⟩
private theorem c84 : r84.HasChecks := ⟨[(0,4),(3,0),(4,5),(5,3)],by decide +kernel⟩
private def r85 : Entry := ⟨0x20200042304000,0x4013,9,0xb0168002b109000686240019181⟩
private theorem c85 : r85.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,5),(3,0),(4,5),(5,3)],by decide +kernel⟩
private def r86 : Entry := ⟨0x20200080004000,0x3541,14,0x470000011600⟩
private theorem c86 : r86.HasChecks := ⟨[(1,4),(3,1),(4,5),(5,3)],by decide +kernel⟩
private def r87 : Entry := ⟨0x20200082300010,0x4103,9,0xb014c002b109000686240019188⟩
private theorem c87 : r87.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,5),(3,1),(4,5),(5,3)],by decide +kernel⟩
private def r88 : Entry := ⟨0x202000c0300010,0x4125,1,0x325a000189480003809⟩
private theorem c88 : r88.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(4,5),(5,3)],by decide +kernel⟩
private def r89 : Entry := ⟨0x202000c0304000,0x4025,1,0x3253000189480003809⟩
private theorem c89 : r89.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(4,5),(5,3)],by decide +kernel⟩
private def r90 : Entry := ⟨0x202000c2104000,0x4012,5,0x210700022c090008b0040011c01⟩
private theorem c90 : r90.HasChecks := ⟨[(1,4),(2,0),(2,5),(3,0),(3,1),(4,5),(5,3)],by decide +kernel⟩
private def r91 : Entry := ⟨0x202000c2200010,0x4102,5,0x2108c0022c090008b0200011c08⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,1),(2,5),(3,0),(3,1),(4,5),(5,3)],by decide +kernel⟩
private def r92 : Entry := ⟨0x20210000000008,0x4350,11,0x390000003200⟩
private theorem c92 : r92.HasChecks := ⟨[(0,3),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r93 : Entry := ⟨0x2021000000300c,0x4251,4,0xe500000189000005240⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r94 : Entry := ⟨0x2021000000500c,0x5231,8,0x3468100088910001a046⟩
private theorem c94 : r94.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r95 : Entry := ⟨0x20210000007004,0x5230,13,0xe710000d4980002b070⟩
private theorem c95 : r95.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(4,0),(4,5),(5,3)],by decide +kernel⟩

def block1 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block1 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block1_checked (r : Entry) (h : r ∈ block1) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
