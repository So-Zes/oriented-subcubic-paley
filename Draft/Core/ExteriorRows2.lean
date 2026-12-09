module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 3 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x20210002003004,0x4301,8,0xe503000d0a040023280⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(1,2),(1,3),(2,5),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r1 : Entry := ⟨0x20210002003008,0x1042,1,0x1181b000458c80008a19⟩
private theorem c1 : r1.HasChecks := ⟨[(0,3),(1,2),(1,3),(2,5),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r2 : Entry := ⟨0x20210002005008,0x231,4,0x32306000681180019045⟩
private theorem c2 : r2.HasChecks := ⟨[(0,3),(1,2),(1,4),(2,5),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r3 : Entry := ⟨0x20210002006004,0x3210,10,0x15858000d5c200035688⟩
private theorem c3 : r3.HasChecks := ⟨[(0,2),(1,3),(1,4),(2,5),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r4 : Entry := ⟨0x20210040000000,0x5043,3,0xac0100019002⟩
private theorem c4 : r4.HasChecks := ⟨[(3,0),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r5 : Entry := ⟨0x20210040304000,0x5132,4,0x35222000c8030002b00c⟩
private theorem c5 : r5.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r6 : Entry := ⟨0x20210042204000,0x3120,1,0x15658000af1400015608⟩
private theorem c6 : r6.HasChecks := ⟨[(1,4),(2,1),(2,5),(3,0),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r7 : Entry := ⟨0x20210080304000,0x3052,5,0x68030000e421000190840006211⟩
private theorem c7 : r7.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r8 : Entry := ⟨0x20210082104000,0x3021,1,0x1164300047108000c601⟩
private theorem c8 : r8.HasChecks := ⟨[(1,4),(2,0),(2,5),(3,1),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r9 : Entry := ⟨0x20210082300000,0x3014,8,0x10c5a000420240008781⟩
private theorem c9 : r9.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,1),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r10 : Entry := ⟨0x202100c0300000,0x1524,6,0x106c4000809680008a12⟩
private theorem c10 : r10.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r11 : Entry := ⟨0x202100c2200000,0x2041,1,0x29cc300066e080020cc1⟩
private theorem c11 : r11.HasChecks := ⟨[(2,1),(2,5),(3,0),(3,1),(4,0),(4,5),(5,3)],by decide +kernel⟩
private def r12 : Entry := ⟨0x2022000000101c,0x5231,13,0xe702000d4910002b046⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r13 : Entry := ⟨0x20220000002000,0x4351,11,0x390000003200⟩
private theorem c13 : r13.HasChecks := ⟨[(1,3),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r14 : Entry := ⟨0x2022000000300c,0x4250,4,0xe500000189000005240⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r15 : Entry := ⟨0x20220000003014,0x5230,8,0x3468800088980001a070⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r16 : Entry := ⟨0x2022000200100c,0x4310,8,0xe518000d0a200023280⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(2,5),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r17 : Entry := ⟨0x20220002001018,0x3201,10,0x15843000d5c040035681⟩
private theorem c17 : r17.HasChecks := ⟨[(0,3),(0,4),(1,2),(2,5),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r18 : Entry := ⟨0x2022000200200c,0x142,1,0x1181b000458580008a0b⟩
private theorem c18 : r18.HasChecks := ⟨[(0,2),(0,3),(1,3),(2,5),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r19 : Entry := ⟨0x20220002002014,0x1230,4,0x32330000681c00019068⟩
private theorem c19 : r19.HasChecks := ⟨[(0,2),(0,4),(1,3),(2,5),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r20 : Entry := ⟨0x20220040300010,0x3152,5,0x68084000e40c00019030000620a⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r21 : Entry := ⟨0x20220042200010,0x3120,1,0x1165800047140000c608⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,1),(2,5),(3,0),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r22 : Entry := ⟨0x20220042300000,0x3104,8,0x10c53000420240008788⟩
private theorem c22 : r22.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,0),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r23 : Entry := ⟨0x20220080000000,0x5143,3,0xac0800019010⟩
private theorem c23 : r23.HasChecks := ⟨[(3,1),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r24 : Entry := ⟨0x20220080300010,0x5032,4,0x35214000c8084002b021⟩
private theorem c24 : r24.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r25 : Entry := ⟨0x20220082100010,0x3021,1,0x15643000af1080015601⟩
private theorem c25 : r25.HasChecks := ⟨[(0,4),(2,0),(2,5),(3,1),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r26 : Entry := ⟨0x202200c0300000,0x524,6,0x106e00008094c0008a12⟩
private theorem c26 : r26.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r27 : Entry := ⟨0x202200c2100000,0x2140,1,0x29cd800066e400020cc8⟩
private theorem c27 : r27.HasChecks := ⟨[(2,0),(2,5),(3,0),(3,1),(4,1),(4,5),(5,3)],by decide +kernel⟩
private def r28 : Entry := ⟨0x30000000100008,0x2350,3,0x6250000084c0⟩
private theorem c28 : r28.HasChecks := ⟨[(0,3),(2,0),(5,2),(5,3)],by decide +kernel⟩
private def r29 : Entry := ⟨0x30000040000004,0x3250,3,0x62c000008680⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(3,0),(5,2),(5,3)],by decide +kernel⟩
private def r30 : Entry := ⟨0x30020400001408,0x4205,13,0x1913000191040005270⟩
private theorem c30 : r30.HasChecks := ⟨[(0,3),(1,0),(1,2),(3,4),(4,1),(5,2),(5,3)],by decide +kernel⟩
private def r31 : Entry := ⟨0x30020400100408,0x4215,4,0x650d0001a1080005842⟩
private theorem c31 : r31.HasChecks := ⟨[(0,3),(1,0),(2,0),(3,4),(4,1),(5,2),(5,3)],by decide +kernel⟩
private def r32 : Entry := ⟨0x30020400101008,0x451,19,0xea840003aa0c0003445⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,2),(2,0),(3,4),(4,1),(5,2),(5,3)],by decide +kernel⟩
private def r33 : Entry := ⟨0x300a0040000006,0x4251,1,0xbac600039a140003846⟩
private theorem c33 : r33.HasChecks := ⟨[(0,1),(0,2),(3,0),(4,1),(4,3),(5,2),(5,3)],by decide +kernel⟩
private def r34 : Entry := ⟨0x300a0040001002,0x2504,2,0xc098c00108d1⟩
private theorem c34 : r34.HasChecks := ⟨[(0,1),(1,2),(3,0),(4,1),(4,3),(5,2),(5,3)],by decide +kernel⟩
private def r35 : Entry := ⟨0x300a0040001004,0x4510,8,0x1671800032a20000ba80⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(1,2),(3,0),(4,1),(4,3),(5,2),(5,3)],by decide +kernel⟩
private def r36 : Entry := ⟨0x40000002000014,0x2405,3,0x1050c00020c1⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,4),(2,5),(5,4)],by decide +kernel⟩
private def r37 : Entry := ⟨0x4000000200301c,0x5341,8,0x3348100084a000018246⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,5),(5,4)],by decide +kernel⟩
private def r38 : Entry := ⟨0x40000002005000,0x2415,3,0x1056000020c8⟩
private theorem c38 : r38.HasChecks := ⟨[(1,2),(1,4),(2,5),(5,4)],by decide +kernel⟩
private def r39 : Entry := ⟨0x4000000200700c,0x5340,8,0x3348800084a000018270⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,5),(5,4)],by decide +kernel⟩
private def r40 : Entry := ⟨0x40000002100010,0x2450,11,0x2860000010c0⟩
private theorem c40 : r40.HasChecks := ⟨[(0,4),(2,0),(2,5),(5,4)],by decide +kernel⟩
private def r41 : Entry := ⟨0x40000002204000,0x2451,11,0x2860000010c0⟩
private theorem c41 : r41.HasChecks := ⟨[(1,4),(2,1),(2,5),(5,4)],by decide +kernel⟩
private def r42 : Entry := ⟨0x400000c2300010,0x3415,4,0x4d88000073000001ac0⟩
private theorem c42 : r42.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,5),(3,0),(3,1),(5,4)],by decide +kernel⟩
private def r43 : Entry := ⟨0x400000c2304000,0x3405,4,0x4d81000073000001ac0⟩
private theorem c43 : r43.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,5),(3,0),(3,1),(5,4)],by decide +kernel⟩
private def r44 : Entry := ⟨0x40000800000018,0x3405,3,0x1280c0002601⟩
private theorem c44 : r44.HasChecks := ⟨[(0,3),(0,4),(3,5),(5,4)],by decide +kernel⟩
private def r45 : Entry := ⟨0x4000080000301c,0x5241,8,0x33481000851000018246⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,5),(5,4)],by decide +kernel⟩
private def r46 : Entry := ⟨0x40000800006000,0x3415,3,0x128600002608⟩
private theorem c46 : r46.HasChecks := ⟨[(1,3),(1,4),(3,5),(5,4)],by decide +kernel⟩
private def r47 : Entry := ⟨0x4000080000700c,0x5240,8,0x33488000851000018270⟩
private theorem c47 : r47.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,5),(5,4)],by decide +kernel⟩
private def r48 : Entry := ⟨0x40000840000010,0x3450,11,0x2b0000001600⟩
private theorem c48 : r48.HasChecks := ⟨[(0,4),(3,0),(3,5),(5,4)],by decide +kernel⟩
private def r49 : Entry := ⟨0x40000880004000,0x3451,11,0x2b0000001600⟩
private theorem c49 : r49.HasChecks := ⟨[(1,4),(3,1),(3,5),(5,4)],by decide +kernel⟩
private def r50 : Entry := ⟨0x400008c0300010,0x2415,4,0x4d8800005e000001740⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,5),(5,4)],by decide +kernel⟩
private def r51 : Entry := ⟨0x400008c0304000,0x2405,4,0x4d8100005e000001740⟩
private theorem c51 : r51.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,5),(5,4)],by decide +kernel⟩
private def r52 : Entry := ⟨0x40010002000004,0x452,14,0x28018000a003⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(2,5),(4,0),(5,4)],by decide +kernel⟩
private def r53 : Entry := ⟨0x4001000200300c,0x5314,1,0x18689000c12240018244⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,5),(4,0),(5,4)],by decide +kernel⟩
private def r54 : Entry := ⟨0x4001000200600c,0x5321,5,0x6308001424600050818000a206⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,5),(4,0),(5,4)],by decide +kernel⟩
private def r55 : Entry := ⟨0x40010002007008,0x5320,9,0x95320001d2600004c9c0000b230⟩
private theorem c55 : r55.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,5),(4,0),(5,4)],by decide +kernel⟩
private def r56 : Entry := ⟨0x40010002100000,0x5024,3,0xa03100018042⟩
private theorem c56 : r56.HasChecks := ⟨[(2,0),(2,5),(4,0),(5,4)],by decide +kernel⟩
private def r57 : Entry := ⟨0x400100c2104000,0x1532,15,0x2521a00034868000b014⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,5),(3,0),(3,1),(4,0),(5,4)],by decide +kernel⟩
private def r58 : Entry := ⟨0x400100c2204000,0x532,6,0x166200009884c000d00a⟩
private theorem c58 : r58.HasChecks := ⟨[(1,4),(2,1),(2,5),(3,0),(3,1),(4,0),(5,4)],by decide +kernel⟩
private def r59 : Entry := ⟨0x400100c2300000,0x3451,1,0xb7800002b60c00016c5⟩
private theorem c59 : r59.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,0),(3,1),(4,0),(5,4)],by decide +kernel⟩
private def r60 : Entry := ⟨0x40010180108002,0x5243,4,0x31115000c01880028062⟩
private theorem c60 : r60.HasChecks := ⟨[(0,1),(1,5),(2,0),(3,1),(3,2),(4,0),(5,4)],by decide +kernel⟩
private def r61 : Entry := ⟨0x40010800000008,0x453,14,0x28018000a003⟩
private theorem c61 : r61.HasChecks := ⟨[(0,3),(3,5),(4,0),(5,4)],by decide +kernel⟩
private def r62 : Entry := ⟨0x4001080000300c,0x5214,1,0x184c9000c12240018244⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,5),(4,0),(5,4)],by decide +kernel⟩
private def r63 : Entry := ⟨0x4001080000500c,0x5231,5,0x5c08001424600050118000a046⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,5),(4,0),(5,4)],by decide +kernel⟩
private def r64 : Entry := ⟨0x40010800007004,0x5230,9,0x95a20001d2600004c9c0000b070⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,5),(4,0),(5,4)],by decide +kernel⟩
private def r65 : Entry := ⟨0x40010840000000,0x5034,3,0xa18100018202⟩
private theorem c65 : r65.HasChecks := ⟨[(3,0),(3,5),(4,0),(5,4)],by decide +kernel⟩
private def r66 : Entry := ⟨0x40010840304000,0x1523,15,0x2505a00034168000b014⟩
private theorem c66 : r66.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,5),(4,0),(5,4)],by decide +kernel⟩
private def r67 : Entry := ⟨0x40010880304000,0x523,6,0x160e00009814c000d00a⟩
private theorem c67 : r67.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,5),(4,0),(5,4)],by decide +kernel⟩
private def r68 : Entry := ⟨0x400108c0300000,0x2451,1,0xbcc00002b60c00016c5⟩
private theorem c68 : r68.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,5),(4,0),(5,4)],by decide +kernel⟩
private def r69 : Entry := ⟨0x40020002001000,0x1452,14,0x280c0000a018⟩
private theorem c69 : r69.HasChecks := ⟨[(1,2),(2,5),(4,1),(5,4)],by decide +kernel⟩
private def r70 : Entry := ⟨0x4002000200201c,0x5321,9,0x95304001d2440004c918000b206⟩
private theorem c70 : r70.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,5),(4,1),(5,4)],by decide +kernel⟩
private def r71 : Entry := ⟨0x4002000200300c,0x5304,1,0x18689000c12240018260⟩
private theorem c71 : r71.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,5),(4,1),(5,4)],by decide +kernel⟩
private def r72 : Entry := ⟨0x40020002003018,0x5320,5,0x63400014270000508c0000a230⟩
private theorem c72 : r72.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,5),(4,1),(5,4)],by decide +kernel⟩
private def r73 : Entry := ⟨0x40020002200000,0x5124,3,0xa03800018050⟩
private theorem c73 : r73.HasChecks := ⟨[(2,1),(2,5),(4,1),(5,4)],by decide +kernel⟩
private def r74 : Entry := ⟨0x400200c2100010,0x1532,6,0x1660400098868000d011⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,0),(2,5),(3,0),(3,1),(4,1),(5,4)],by decide +kernel⟩
private def r75 : Entry := ⟨0x400200c2200010,0x532,15,0x252130003484c000b022⟩
private theorem c75 : r75.HasChecks := ⟨[(0,4),(2,1),(2,5),(3,0),(3,1),(4,1),(5,4)],by decide +kernel⟩
private def r76 : Entry := ⟨0x400200c2300000,0x3450,1,0xb7800002b66000016e8⟩
private theorem c76 : r76.HasChecks := ⟨[(2,0),(2,1),(2,5),(3,0),(3,1),(4,1),(5,4)],by decide +kernel⟩
private def r77 : Entry := ⟨0x4002080000101c,0x5231,9,0x95a04001d2440004c918000b046⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,5),(4,1),(5,4)],by decide +kernel⟩
private def r78 : Entry := ⟨0x40020800002000,0x1453,14,0x280c0000a018⟩
private theorem c78 : r78.HasChecks := ⟨[(1,3),(3,5),(4,1),(5,4)],by decide +kernel⟩
private def r79 : Entry := ⟨0x4002080000300c,0x5204,1,0x184c9000c12240018260⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,5),(4,1),(5,4)],by decide +kernel⟩
private def r80 : Entry := ⟨0x40020800003014,0x5230,5,0x5c400014270000501c0000a070⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,5),(4,1),(5,4)],by decide +kernel⟩
private def r81 : Entry := ⟨0x40020840300010,0x1523,6,0x160c400098168000d011⟩
private theorem c81 : r81.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,5),(4,1),(5,4)],by decide +kernel⟩
private def r82 : Entry := ⟨0x40020880000000,0x5134,3,0xa18800018210⟩
private theorem c82 : r82.HasChecks := ⟨[(3,1),(3,5),(4,1),(5,4)],by decide +kernel⟩
private def r83 : Entry := ⟨0x40020880300010,0x523,15,0x250530003414c000b022⟩
private theorem c83 : r83.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,5),(4,1),(5,4)],by decide +kernel⟩
private def r84 : Entry := ⟨0x400208c0300000,0x2450,1,0xbcc00002b66000016e8⟩
private theorem c84 : r84.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,5),(4,1),(5,4)],by decide +kernel⟩
private def r85 : Entry := ⟨0x40410004108002,0x2516,1,0x1d0c80004c620000b0c5⟩
private theorem c85 : r85.HasChecks := ⟨[(0,1),(1,5),(2,0),(2,6),(4,0),(4,6),(5,4)],by decide +kernel⟩
private def r86 : Entry := ⟨0x50000000000014,0x4250,12,0x282000001040⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,4),(5,2),(5,4)],by decide +kernel⟩
private def r87 : Entry := ⟨0x5000000000301c,0x4351,5,0x6240c000a280000089000001240⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(5,2),(5,4)],by decide +kernel⟩
private def r88 : Entry := ⟨0x50000000005000,0x4251,12,0x282000001040⟩
private theorem c88 : r88.HasChecks := ⟨[(1,2),(1,4),(5,2),(5,4)],by decide +kernel⟩
private def r89 : Entry := ⟨0x5000000000700c,0x4350,5,0x62460000a280000089000001240⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(5,2),(5,4)],by decide +kernel⟩
private def r90 : Entry := ⟨0x50000000100010,0x2450,3,0x70500000a0c0⟩
private theorem c90 : r90.HasChecks := ⟨[(0,4),(2,0),(5,2),(5,4)],by decide +kernel⟩
private def r91 : Entry := ⟨0x50000000204000,0x2451,3,0x70500000a0c0⟩
private theorem c91 : r91.HasChecks := ⟨[(1,4),(2,1),(5,2),(5,4)],by decide +kernel⟩
private def r92 : Entry := ⟨0x500000c0300010,0x1435,10,0x16a400010968000225d⟩
private theorem c92 : r92.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(5,2),(5,4)],by decide +kernel⟩
private def r93 : Entry := ⟨0x500000c0304000,0x435,10,0x16a40001094c000226b⟩
private theorem c93 : r93.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(5,2),(5,4)],by decide +kernel⟩
private def r94 : Entry := ⟨0x50000800003014,0x4301,6,0x185030002e204002a280⟩
private theorem c94 : r94.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,5),(5,2),(5,4)],by decide +kernel⟩
private def r95 : Entry := ⟨0x50000800003018,0x1402,1,0x33a19000a98c40031818⟩
private theorem c95 : r95.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,5),(5,2),(5,4)],by decide +kernel⟩

def block2 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block2 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block2_checked (r : Entry) (h : r ∈ block2) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
