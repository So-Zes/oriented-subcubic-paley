module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 25 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x100600900080201400000300c,0x6471,0,0x4a76201c149485⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r1 : Entry := ⟨0x100600900080201400000500c,0x1376,0,0xb8872b45d0162a8⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r2 : Entry := ⟨0x100600900080201400000600c,0x6271,0,0xa4a6650cb164246⟩
private theorem c2 : r2.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r3 : Entry := ⟨0x1006009000802014000007004,0x3760,0,0x129cd222e21ba88⟩
private theorem c3 : r3.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r4 : Entry := ⟨0x1006009000802014000007008,0x6270,0,0x4a76560b166260⟩
private theorem c4 : r4.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r5 : Entry := ⟨0x1006009000802014040304000,0x7316,0,0xb906ee21da11383⟩
private theorem c5 : r5.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r6 : Entry := ⟨0x1006009000802014080304000,0x6730,0,0x16ad4e621353150⟩
private theorem c6 : r6.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r7 : Entry := ⟨0x10060090008020140c0104000,0x1276,0,0xb886ed41d01226b⟩
private theorem c7 : r7.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r8 : Entry := ⟨0x10060090008020140c0204000,0x276,0,0xb8866dcab02425d⟩
private theorem c8 : r8.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r9 : Entry := ⟨0x10060090008020140c0300000,0x7641,0,0x715c5b160a50d81⟩
private theorem c9 : r9.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r10 : Entry := ⟨0x100600900080202400000101c,0x3761,0,0x129cd206e21ba81⟩
private theorem c10 : r10.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r11 : Entry := ⟨0x100600900080202400000201c,0x6271,0,0x4a7650cb166244⟩
private theorem c11 : r11.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r12 : Entry := ⟨0x100600900080202400000300c,0x6470,0,0x4a76201c1494a8⟩
private theorem c12 : r12.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r13 : Entry := ⟨0x1006009000802024000003014,0x376,0,0xb8872b29d016285⟩
private theorem c13 : r13.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r14 : Entry := ⟨0x1006009000802024000003018,0x6270,0,0xa4a66560b164270⟩
private theorem c14 : r14.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r15 : Entry := ⟨0x1006009000802024040300010,0x6731,0,0x16ad4e0e1353142⟩
private theorem c15 : r15.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r16 : Entry := ⟨0x1006009000802024080300010,0x7306,0,0xb906ee05da11398⟩
private theorem c16 : r16.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x10060090008020240c0100010,0x1276,0,0xb8866d5ab02426b⟩
private theorem c17 : r17.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x10060090008020240c0200010,0x276,0,0xb886ed09d01225d⟩
private theorem c18 : r18.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x10060090008020240c0300000,0x7640,0,0x715c5ba20a50d88⟩
private theorem c19 : r19.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,5),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x100601100080200400000301c,0x7514,0,0x516a1b394b88485⟩
private theorem c20 : r20.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x100601100080200400000700c,0x7504,0,0x516a1bc54b884a8⟩
private theorem c21 : r21.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x10060110008020040c0300010,0x7451,0,0x41435b115b81780⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x10060110008020040c0304000,0x7450,0,0x41435b815b81780⟩
private theorem c23 : r23.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x100601100080201400000300c,0x7541,0,0x453a64094b88481⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x100601100080201400000500c,0x3751,0,0x52e25214e2c4a81⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x100601100080201400000600c,0x2751,0,0x52e25214b344541⟩
private theorem c26 : r26.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x1006011000802014000007004,0x3750,0,0x52e3522162c5a88⟩
private theorem c27 : r27.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x1006011000802014000007008,0x5270,0,0xc4b56560312e260⟩
private theorem c28 : r28.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x1006011000802014040304000,0x5731,0,0x76844e0d12e9142⟩
private theorem c29 : r29.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x1006011000802014080304000,0x5730,0,0xd6854e6012ab150⟩
private theorem c30 : r30.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x10060110008020140c0104000,0x1275,0,0x38b12d58d08026a⟩
private theorem c31 : r31.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x10060110008020140c0204000,0x275,0,0x38b02dc8d084255⟩
private theorem c32 : r32.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x10060110008020140c0300000,0x7154,0,0x41421bb0da80809⟩
private theorem c33 : r33.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x100601100080202400000101c,0x3751,0,0x52e3520562c5a81⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x100601100080202400000201c,0x5271,0,0xc4b5650c312e244⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x100601100080202400000300c,0x7540,0,0x453a64414b88488⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x1006011000802024000003014,0x3750,0,0x52e252a0e2c4a88⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x1006011000802024000003018,0x2750,0,0x52e252a0b344548⟩
private theorem c38 : r38.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x1006011000802024040300010,0x5731,0,0xd6854e0c12ab142⟩
private theorem c39 : r39.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x1006011000802024080300010,0x5730,0,0x76844e6112e9150⟩
private theorem c40 : r40.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x10060110008020240c0100010,0x1275,0,0x38b02d58d08426a⟩
private theorem c41 : r41.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x10060110008020240c0200010,0x275,0,0x38b12dc8d080255⟩
private theorem c42 : r42.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x10060110008020240c0300000,0x7054,0,0x41421b94da80809⟩
private theorem c43 : r43.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,9),(7,2),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x100601900000200400000301c,0x5941,0,0xa42461009768903⟩
private theorem c44 : r44.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x100601900000200400000700c,0x5940,0,0xa42461009768918⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x10060190000020040c0300010,0x5941,0,0xa2a45e009968d83⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x10060190000020040c0304000,0x5940,0,0xa2a45e009968d98⟩
private theorem c47 : r47.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x100601900000201400000300c,0x5941,0,0xa424640c9768902⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x100601900000201400000500c,0x5931,0,0xb425091892ac085⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x100601900000201400000600c,0x5921,0,0xb4250918b76c405⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x1006019000002014000007004,0x5930,0,0xb424c9c092ae0a8⟩
private theorem c51 : r51.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x1006019000002014000007008,0x5920,0,0xb424c9c0b76e428⟩
private theorem c52 : r52.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x1006019000002014040304000,0x5913,0,0xa6a4c030996c181⟩
private theorem c53 : r53.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x1006019000002014080304000,0x5903,0,0xa6a5004492ae0e0⟩
private theorem c54 : r54.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x10060190000020140c0104000,0x5912,0,0xa6a4c030976cc01⟩
private theorem c55 : r55.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x10060190000020140c0204000,0x5902,0,0xa6a50044c76e620⟩
private theorem c56 : r56.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x10060190000020140c0300000,0x5941,0,0xa2a4760c9968d81⟩
private theorem c57 : r57.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x100601900000202400000101c,0x5931,0,0xb424c91892ae085⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x100601900000202400000201c,0x5921,0,0xb424c918b76e405⟩
private theorem c59 : r59.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x100601900000202400000300c,0x5940,0,0xa42464409768910⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x1006019000002024000003014,0x5930,0,0xb42509c092ac0a8⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x1006019000002024000003018,0x5920,0,0xb42509c0b76c428⟩
private theorem c62 : r62.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x1006019000002024040300010,0x5913,0,0xa6a5002892ae0c4⟩
private theorem c63 : r63.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x1006019000002024080300010,0x5903,0,0xa6a4c084996c188⟩
private theorem c64 : r64.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x10060190000020240c0100010,0x5912,0,0xa6a50028c76e604⟩
private theorem c65 : r65.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x10060190000020240c0200010,0x5902,0,0xa6a4c084976cc08⟩
private theorem c66 : r66.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x10060190000020240c0300000,0x5940,0,0xa2a476609968d88⟩
private theorem c67 : r67.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1006800000802010000006008,0x5106,2,0x780240cee01c611⟩
private theorem c68 : r68.HasChecks := ⟨[(0,3),(1,3),(1,4),(4,0),(4,9),(5,9),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x10068000008020100c0004000,0x1560,0,0x101ae841e00e628⟩
private theorem c69 : r69.HasChecks := ⟨[(1,4),(3,0),(3,1),(4,0),(4,9),(5,9),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x1006800000802020000002018,0x5016,2,0x7802407ae01c60a⟩
private theorem c70 : r70.HasChecks := ⟨[(0,3),(0,4),(1,3),(4,1),(4,9),(5,9),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x10068000008020200c0000010,0x1506,0,0xcc0b4045e009628⟩
private theorem c71 : r71.HasChecks := ⟨[(0,4),(3,0),(3,1),(4,1),(4,9),(5,9),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x100680800080200000800301c,0x7614,0,0x2d582d2e0a50246⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x100680800080200000800700c,0x7604,0,0x2d582d660a50270⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x10068080008020000c8300010,0x7641,0,0x715c6d026a406c5⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x10068080008020000c8304000,0x7640,0,0x715c6d026a406e8⟩
private theorem c75 : r75.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x100680800080201000800300c,0x4761,0,0x82948913322d900⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x100680800080201000800500c,0x7631,0,0x315d091a6a42046⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x100680800080201000800600c,0x2617,1,0x310d56caa028d63600522c6⟩
private theorem c78 : r78.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x1006808000802010008007004,0x7630,0,0x315d89826a43070⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x1006808000802010008007008,0x726,0,0x76847189d211035⟩
private theorem c80 : r80.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x1006808000802010048304000,0x7631,0,0x715c4d0a6a420c4⟩
private theorem c81 : r81.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x1006808000802010088304000,0x3076,0,0x748454d6b024b81⟩
private theorem c82 : r82.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x10068080008020100c8104000,0x7216,0,0xcd094529da11c43⟩
private theorem c83 : r83.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x10068080008020100c8204000,0x6720,0,0x16ad71621353a10⟩
private theorem c84 : r84.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x10068080008020100c8300000,0x7641,0,0x715c6d0a6a406c4⟩
private theorem c85 : r85.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x100680800080202000800101c,0x7631,0,0x315d89126a43046⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x100680800080202000800201c,0x1726,0,0x76847151d21102e⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x100680800080202000800300c,0x4760,0,0x82948983322d900⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x1006808000802020008003014,0x7630,0,0x315d09c26a42070⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x1006808000802020008003018,0x2607,1,0x310d56d1a028d6a600522f0⟩
private theorem c90 : r90.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x1006808000802020048300010,0x3176,0,0x748454bab024b88⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x1006808000802020088300010,0x7630,0,0x715c4d426a420e0⟩
private theorem c92 : r92.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x10068080008020200c8100010,0x6721,0,0x16ad710e1353a02⟩
private theorem c93 : r93.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x10068080008020200c8200010,0x7206,0,0xcd094545da11c58⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x10068080008020200c8300000,0x7640,0,0x715c6d426a406e0⟩
private theorem c95 : r95.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,9),(7,5),(8,3),(8,5),(8,6),(9,6)],by decide +kernel⟩

def block24 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block24 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block24_checked (r : Entry) (h : r ∈ block24) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
