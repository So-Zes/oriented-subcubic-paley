module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 14 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x80481820000200000800301c,0x8514,0,0x2a6a1b3a5c08485⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r1 : Entry := ⟨0x80481820000200000800700c,0x8504,0,0x2a6a1bc65c084a8⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r2 : Entry := ⟨0x8048182000020000c8300010,0x8514,0,0x29ca362e5088d83⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r3 : Entry := ⟨0x8048182000020000c8304000,0x8504,0,0x29ca36665088d98⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0x80481820000201000800300c,0x5481,0,0x4b554018869485⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0x80481820000201000800500c,0x5381,0,0xa4b46c0c872c246⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0x80481820000201000800600c,0x1285,0,0xa7311d458a86468⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0x804818200002010008007004,0x5380,0,0x4b56c60872e260⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0x804818200002010008007008,0x2850,0,0x1662d2229cc3548⟩
private theorem c8 : r8.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r9 : Entry := ⟨0x804818200002010048304000,0x1385,0,0xa730ed418a8626b⟩
private theorem c9 : r9.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r10 : Entry := ⟨0x804818200002010088304000,0x385,0,0xa7306dcb070425d⟩
private theorem c10 : r10.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r11 : Entry := ⟨0x8048182000020100c8104000,0x8215,0,0xab30f521da81c43⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r12 : Entry := ⟨0x8048182000020100c8204000,0x5820,0,0x16e5716192ae620⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r13 : Entry := ⟨0x8048182000020100c8300000,0x8541,0,0x6a6a5b165088d81⟩
private theorem c13 : r13.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r14 : Entry := ⟨0x80481820000202000800101c,0x5381,0,0x4b56c0c872e244⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r15 : Entry := ⟨0x80481820000202000800201c,0x2851,0,0x1662d2069cc3541⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r16 : Entry := ⟨0x80481820000202000800300c,0x5480,0,0x4b5540188694a8⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r17 : Entry := ⟨0x804818200002020008003014,0x5380,0,0xa4b46c60872c270⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r18 : Entry := ⟨0x804818200002020008003018,0x285,0,0xa7311d298a86445⟩
private theorem c18 : r18.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r19 : Entry := ⟨0x804818200002020048300010,0x1385,0,0xa7306d5b070426b⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r20 : Entry := ⟨0x804818200002020088300010,0x385,0,0xa730ed098a8625d⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r21 : Entry := ⟨0x8048182000020200c8100010,0x5821,0,0x16e5710d92ae604⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r22 : Entry := ⟨0x8048182000020200c8200010,0x8205,0,0xab30f505da81c58⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0x8048182000020200c8300000,0x8540,0,0x6a6a5ba25088d88⟩
private theorem c23 : r23.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,6),(9,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0x806000200002014000006008,0x6105,1,0x2e0c4a1974619846e0c3408⟩
private theorem c24 : r24.HasChecks := ⟨[(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0x8060002000020140c0004000,0x6105,0,0x7421a0a73145c08⟩
private theorem c25 : r25.HasChecks := ⟨[(1,4),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0x806000200002024000002018,0x6015,1,0x2e0c4a0b7461982ae0c3401⟩
private theorem c26 : r26.HasChecks := ⟨[(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(6,9),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0x8060002000020240c0000010,0x6015,0,0x7421a0373145c01⟩
private theorem c27 : r27.HasChecks := ⟨[(0,4),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0x80600920000200400000301c,0x7614,0,0x515c1b394a70485⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0x80600920000200400000700c,0x7604,0,0x515c1bc54a704a8⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0x8060092000020040c0300010,0x7461,0,0x41195b115a31780⟩
private theorem c30 : r30.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0x8060092000020040c0304000,0x7460,0,0x41195b815a31780⟩
private theorem c31 : r31.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0x80600920000201400000300c,0x7641,0,0x455664094a70481⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r33 : Entry := ⟨0x80600920000201400000500c,0x3761,0,0x529c5214e21ca81⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r34 : Entry := ⟨0x80600920000201400000600c,0x2761,0,0x529c5214b22c541⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r35 : Entry := ⟨0x806009200002014000007004,0x3760,0,0x529d5221621da88⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r36 : Entry := ⟨0x806009200002014000007008,0x6270,0,0xc4a765603166260⟩
private theorem c36 : r36.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r37 : Entry := ⟨0x806009200002014040304000,0x6731,0,0x76a04e0d1359142⟩
private theorem c37 : r37.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r38 : Entry := ⟨0x806009200002014080304000,0x6730,0,0xd6a14e601353150⟩
private theorem c38 : r38.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r39 : Entry := ⟨0x8060092000020140c0104000,0x1276,0,0x3887ad40d01026a⟩
private theorem c39 : r39.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r40 : Entry := ⟨0x8060092000020140c0204000,0x276,0,0x38862dc8d014255⟩
private theorem c40 : r40.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r41 : Entry := ⟨0x8060092000020140c0300000,0x7164,0,0x41181bb0da10809⟩
private theorem c41 : r41.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r42 : Entry := ⟨0x80600920000202400000101c,0x3761,0,0x529d5205621da81⟩
private theorem c42 : r42.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r43 : Entry := ⟨0x80600920000202400000201c,0x6271,0,0xc4a7650c3166244⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r44 : Entry := ⟨0x80600920000202400000300c,0x7640,0,0x455664414a70488⟩
private theorem c44 : r44.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r45 : Entry := ⟨0x806009200002024000003014,0x3760,0,0x529c52a0e21ca88⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r46 : Entry := ⟨0x806009200002024000003018,0x2760,0,0x529c52a0b22c548⟩
private theorem c46 : r46.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r47 : Entry := ⟨0x806009200002024040300010,0x6731,0,0xd6a14e0c1353142⟩
private theorem c47 : r47.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r48 : Entry := ⟨0x806009200002024080300010,0x6730,0,0x76a04e611359150⟩
private theorem c48 : r48.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0x8060092000020240c0100010,0x1276,0,0x38862d58d01426a⟩
private theorem c49 : r49.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0x8060092000020240c0200010,0x276,0,0x38872dc8d010255⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0x8060092000020240c0300000,0x7064,0,0x41181b94da10809⟩
private theorem c51 : r51.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0x80601120000200400000301c,0x7514,0,0x316a1b3a6a08485⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0x80601120000200400000700c,0x7504,0,0x316a1bc66a084a8⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0x8060112000020040c0300010,0x7514,0,0x2d4a362e0a88d83⟩
private theorem c54 : r54.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0x8060112000020040c0304000,0x7504,0,0x2d4a36660a88d98⟩
private theorem c55 : r55.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0x80601120000201400000300c,0x5471,0,0x4b56201c069485⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0x80601120000201400000500c,0x1375,0,0xb8b12b45d0862a8⟩
private theorem c57 : r57.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0x80601120000201400000600c,0x5271,0,0xa4b4650cb12c246⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0x806011200002014000007004,0x3750,0,0x12e2d222e2c3a88⟩
private theorem c59 : r59.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0x806011200002014000007008,0x5270,0,0x4b56560b12e260⟩
private theorem c60 : r60.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0x806011200002014040304000,0x7315,0,0xb930ee21da81383⟩
private theorem c61 : r61.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0x806011200002014080304000,0x5730,0,0x16e54e6192ae0e0⟩
private theorem c62 : r62.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0x8060112000020140c0104000,0x1275,0,0xb8b0ed41d08226b⟩
private theorem c63 : r63.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0x8060112000020140c0204000,0x275,0,0xb8b06dcab10425d⟩
private theorem c64 : r64.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0x8060112000020140c0300000,0x7541,0,0x716a5b160a88d81⟩
private theorem c65 : r65.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0x80601120000202400000101c,0x3751,0,0x12e2d206e2c3a81⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0x80601120000202400000201c,0x5271,0,0x4b5650cb12e244⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0x80601120000202400000300c,0x5470,0,0x4b56201c0694a8⟩
private theorem c68 : r68.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0x806011200002024000003014,0x375,0,0xb8b12b29d086285⟩
private theorem c69 : r69.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0x806011200002024000003018,0x5270,0,0xa4b46560b12c270⟩
private theorem c70 : r70.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0x806011200002024040300010,0x5731,0,0x16e54e0d92ae142⟩
private theorem c71 : r71.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0x806011200002024080300010,0x7305,0,0xb930ee05da81398⟩
private theorem c72 : r72.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0x8060112000020240c0100010,0x1275,0,0xb8b06d5ab10426b⟩
private theorem c73 : r73.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0x8060112000020240c0200010,0x275,0,0xb8b0ed09d08225d⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0x8060112000020240c0300000,0x7540,0,0x716a5ba20a88d88⟩
private theorem c75 : r75.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0x80601900000200400000301c,0x6941,0,0xa42461009768903⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0x80601900000200400000700c,0x6940,0,0xa42461009768918⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0x8060190000020040c0300010,0x6941,0,0xa2a45e009968d83⟩
private theorem c78 : r78.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0x8060190000020040c0304000,0x6940,0,0xa2a45e009968d98⟩
private theorem c79 : r79.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0x80601900000201400000300c,0x6941,0,0xa424640c9768902⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0x80601900000201400000500c,0x6931,0,0xb42509189354085⟩
private theorem c81 : r81.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0x80601900000201400000600c,0x6921,0,0xb4250918b76c405⟩
private theorem c82 : r82.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r83 : Entry := ⟨0x806019000002014000007004,0x6930,0,0xb424c9c093560a8⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r84 : Entry := ⟨0x806019000002014000007008,0x6920,0,0xb424c9c0b76e428⟩
private theorem c84 : r84.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r85 : Entry := ⟨0x806019000002014040304000,0x6913,0,0xa6a4c030996c181⟩
private theorem c85 : r85.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r86 : Entry := ⟨0x806019000002014080304000,0x6903,0,0xa6a5004493560e0⟩
private theorem c86 : r86.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r87 : Entry := ⟨0x8060190000020140c0104000,0x6912,0,0xa6a4c030976cc01⟩
private theorem c87 : r87.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r88 : Entry := ⟨0x8060190000020140c0204000,0x6902,0,0xa6a50044c76e620⟩
private theorem c88 : r88.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r89 : Entry := ⟨0x8060190000020140c0300000,0x6941,0,0xa2a4760c9968d81⟩
private theorem c89 : r89.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r90 : Entry := ⟨0x80601900000202400000101c,0x6931,0,0xb424c9189356085⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r91 : Entry := ⟨0x80601900000202400000201c,0x6921,0,0xb424c918b76e405⟩
private theorem c91 : r91.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r92 : Entry := ⟨0x80601900000202400000300c,0x6940,0,0xa42464409768910⟩
private theorem c92 : r92.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r93 : Entry := ⟨0x806019000002024000003014,0x6930,0,0xb42509c093540a8⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r94 : Entry := ⟨0x806019000002024000003018,0x6920,0,0xb42509c0b76c428⟩
private theorem c94 : r94.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩
private def r95 : Entry := ⟨0x806019000002024040300010,0x6913,0,0xa6a5002893560c4⟩
private theorem c95 : r95.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(7,2),(7,5),(7,6),(8,5),(8,6),(9,5)],by decide +kernel⟩

def block13 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block13 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block13_checked (r : Entry) (h : r ∈ block13) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
