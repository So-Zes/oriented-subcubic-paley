module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 21 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0xc06818000000010008007008,0x6920,0,0xa2a58980c36b230⟩
private theorem c0 : r0.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r1 : Entry := ⟨0xc06818000000010048304000,0x6913,0,0xb4a48030b96a0c4⟩
private theorem c1 : r1.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r2 : Entry := ⟨0xc06818000000010088304000,0x6903,0,0xb4a58044b36b188⟩
private theorem c2 : r2.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r3 : Entry := ⟨0xc068180000000100c8104000,0x6912,0,0xb4a480309352604⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0xc068180000000100c8204000,0x6902,0,0xb4a580449353a10⟩
private theorem c4 : r4.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0xc068180000000100c8300000,0x4916,0,0xb580b62cb62db80⟩
private theorem c5 : r5.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0xc0681800000002000800101c,0x6931,0,0xa2a58910b36d103⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0xc0681800000002000800201c,0x6921,0,0xa2a58910c36b206⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0xc0681800000002000800300c,0x4906,0,0xba809bc4b62d840⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r9 : Entry := ⟨0xc06818000000020008003014,0x6930,0,0xa2a48980b36a118⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r10 : Entry := ⟨0xc06818000000020008003018,0x6920,0,0xa2a48980b36a818⟩
private theorem c10 : r10.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r11 : Entry := ⟨0xc06818000000020048300010,0x6913,0,0xb4a58030b36b181⟩
private theorem c11 : r11.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r12 : Entry := ⟨0xc06818000000020088300010,0x6903,0,0xb4a48084b96a0e0⟩
private theorem c12 : r12.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r13 : Entry := ⟨0xc068180000000200c8100010,0x6912,0,0xb4a580309353a02⟩
private theorem c13 : r13.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r14 : Entry := ⟨0xc068180000000200c8200010,0x6902,0,0xb4a480849352620⟩
private theorem c14 : r14.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r15 : Entry := ⟨0xc068180000000200c8300000,0x4906,0,0xb580b664b62db80⟩
private theorem c15 : r15.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(7,5),(7,6),(8,3),(8,5),(8,6),(9,4),(9,5)],by decide +kernel⟩
private def r16 : Entry := ⟨0x1000000080a02010008005004,0x6051,2,0x829681190ac9102⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(1,2),(1,4),(2,7),(4,0),(4,9),(5,7),(5,9),(6,7),(9,6)],by decide +kernel⟩
private def r17 : Entry := ⟨0x1000000080a02010008304000,0x651,2,0xa06706068689183⟩
private theorem c17 : r17.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(4,0),(4,9),(5,7),(5,9),(6,7),(9,6)],by decide +kernel⟩
private def r18 : Entry := ⟨0x1000000080a02020008001014,0x6150,2,0x829681c10ac9110⟩
private theorem c18 : r18.HasChecks := ⟨[(0,2),(0,4),(1,2),(2,7),(4,1),(4,9),(5,7),(5,9),(6,7),(9,6)],by decide +kernel⟩
private def r19 : Entry := ⟨0x1000000080a02020008300010,0x1650,2,0xa06706228689198⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(4,1),(4,9),(5,7),(5,9),(6,7),(9,6)],by decide +kernel⟩
private def r20 : Entry := ⟨0x1000000100c02014000006008,0x6051,2,0x9416881950c9802⟩
private theorem c20 : r20.HasChecks := ⟨[(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,8),(5,9),(6,8),(9,6)],by decide +kernel⟩
private def r21 : Entry := ⟨0x1000000100c020140c0004000,0x651,2,0xa0673006b089c03⟩
private theorem c21 : r21.HasChecks := ⟨[(1,4),(3,0),(3,1),(3,8),(4,0),(4,9),(5,8),(5,9),(6,8),(9,6)],by decide +kernel⟩
private def r22 : Entry := ⟨0x1000000100c02024000002018,0x6150,2,0x941688c150c9810⟩
private theorem c22 : r22.HasChecks := ⟨[(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,8),(5,9),(6,8),(9,6)],by decide +kernel⟩
private def r23 : Entry := ⟨0x1000000100c020240c0000010,0x1650,2,0xa0673022b089c18⟩
private theorem c23 : r23.HasChecks := ⟨[(0,4),(3,0),(3,1),(3,8),(4,1),(4,9),(5,8),(5,9),(6,8),(9,6)],by decide +kernel⟩
private def r24 : Entry := ⟨0x1000001080a02010000005004,0x1605,2,0x80e0852c8880159⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(1,2),(1,4),(4,0),(4,9),(5,7),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r25 : Entry := ⟨0x1000001080a02010000304000,0x6150,1,0x10acd198a1e2c54108c5188⟩
private theorem c25 : r25.HasChecks := ⟨[(1,4),(2,0),(2,1),(4,0),(4,9),(5,7),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r26 : Entry := ⟨0x1000001080a02020000001014,0x1650,2,0xa06702228689118⟩
private theorem c26 : r26.HasChecks := ⟨[(0,2),(0,4),(1,2),(4,1),(4,9),(5,7),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r27 : Entry := ⟨0x1000001080a02020000300010,0x6150,1,0x10ac919841e2454088c4188⟩
private theorem c27 : r27.HasChecks := ⟨[(0,4),(2,0),(2,1),(4,1),(4,9),(5,7),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r28 : Entry := ⟨0x1000001080e0200400000301c,0x6814,0,0x37281b389170903⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r29 : Entry := ⟨0x1000001080e0200400000700c,0x6804,0,0x37281bc49170918⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r30 : Entry := ⟨0x1000001080e020040c0300010,0x6841,0,0xb5a25d009540d83⟩
private theorem c30 : r30.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r31 : Entry := ⟨0x1000001080e020040c0304000,0x6840,0,0xb5a25d009540d98⟩
private theorem c31 : r31.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r32 : Entry := ⟨0x1000001080e0201400000300c,0x6841,0,0xb5a264089170902⟩
private theorem c32 : r32.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r33 : Entry := ⟨0x1000001080e0201400000500c,0x6831,0,0x372909189174046⟩
private theorem c33 : r33.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r34 : Entry := ⟨0x1000001080e0201400000600c,0x2168,1,0x3046cad9011af65182326ce⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r35 : Entry := ⟨0x1000001080e02014000007004,0x6830,0,0x1626c9c091760a8⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r36 : Entry := ⟨0x1000001080e02014000007008,0x286,0,0x648c758a8819c65⟩
private theorem c36 : r36.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r37 : Entry := ⟨0x1000001080e02014040304000,0x6831,0,0xb5a24d089544181⟩
private theorem c37 : r37.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r38 : Entry := ⟨0x1000001080e02014080304000,0x6830,0,0x1626cd421543188⟩
private theorem c38 : r38.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r39 : Entry := ⟨0x1000001080e020140c0104000,0x1682,0,0x275900460a5862c⟩
private theorem c39 : r39.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r40 : Entry := ⟨0x1000001080e020140c0204000,0x6208,0,0x21ad35048176668⟩
private theorem c40 : r40.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r41 : Entry := ⟨0x1000001080e020140c0300000,0x6841,0,0xb7285b149540d81⟩
private theorem c41 : r41.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r42 : Entry := ⟨0x1000001080e0202400000101c,0x6831,0,0x1626c9189176085⟩
private theorem c42 : r42.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r43 : Entry := ⟨0x1000001080e0202400000201c,0x1286,0,0x648c75528819c6c⟩
private theorem c43 : r43.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r44 : Entry := ⟨0x1000001080e0202400000300c,0x6840,0,0xb5a264409170910⟩
private theorem c44 : r44.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r45 : Entry := ⟨0x1000001080e02024000003014,0x6830,0,0x372909c09174070⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r46 : Entry := ⟨0x1000001080e02024000003018,0x2068,1,0x3046cacb011af68982326f1⟩
private theorem c46 : r46.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r47 : Entry := ⟨0x1000001080e02024040300010,0x6831,0,0x1626cd0a1543181⟩
private theorem c47 : r47.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r48 : Entry := ⟨0x1000001080e02024080300010,0x6830,0,0xb5a24d409544188⟩
private theorem c48 : r48.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r49 : Entry := ⟨0x1000001080e020240c0100010,0x6218,0,0x21ad35208176645⟩
private theorem c49 : r49.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r50 : Entry := ⟨0x1000001080e020240c0200010,0x682,0,0x2759002a0a58625⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r51 : Entry := ⟨0x1000001080e020240c0300000,0x6840,0,0xb7285ba09540d88⟩
private theorem c51 : r51.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,7),(7,2),(9,6)],by decide +kernel⟩
private def r52 : Entry := ⟨0x1000001100e0200400000301c,0x6714,0,0x3aa81234e360485⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r53 : Entry := ⟨0x1000001100e0200400000700c,0x6704,0,0x3aa812a4e3604a8⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r54 : Entry := ⟨0x1000001100e020040c0300010,0x1674,0,0x20dc2d5a505826b⟩
private theorem c54 : r54.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r55 : Entry := ⟨0x1000001100e020040c0304000,0x674,0,0x20dc2dca505825d⟩
private theorem c55 : r55.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r56 : Entry := ⟨0x1000001100e0201400000300c,0x6741,0,0xaea25214e360481⟩
private theorem c56 : r56.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r57 : Entry := ⟨0x1000001100e0201400000500c,0x3671,0,0x38d91207206ca81⟩
private theorem c57 : r57.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r58 : Entry := ⟨0x1000001100e0201400000600c,0x2716,0,0xb286d2359231943⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r59 : Entry := ⟨0x1000001100e02014000007004,0x3670,0,0x38d992a0206ba88⟩
private theorem c59 : r59.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r60 : Entry := ⟨0x1000001100e02014000007008,0x2706,0,0xb28712071225958⟩
private theorem c60 : r60.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r61 : Entry := ⟨0x1000001100e02014040304000,0x6713,0,0x12a6c03223420c4⟩
private theorem c61 : r61.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r62 : Entry := ⟨0x1000001100e02014080304000,0x6703,0,0x12a78044a3460e0⟩
private theorem c62 : r62.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r63 : Entry := ⟨0x1000001100e020140c0104000,0x6271,0,0xb8a86d088174645⟩
private theorem c63 : r63.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r64 : Entry := ⟨0x1000001100e020140c0204000,0x6270,0,0x38a9ad408176668⟩
private theorem c64 : r64.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r65 : Entry := ⟨0x1000001100e020140c0300000,0x6741,0,0xaea2760c83706c4⟩
private theorem c65 : r65.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r66 : Entry := ⟨0x1000001100e0202400000101c,0x3671,0,0x38d99214206ba81⟩
private theorem c66 : r66.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r67 : Entry := ⟨0x1000001100e0202400000201c,0x2716,0,0xb28712231225943⟩
private theorem c67 : r67.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r68 : Entry := ⟨0x1000001100e0202400000300c,0x6740,0,0xaea252a0e360488⟩
private theorem c68 : r68.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r69 : Entry := ⟨0x1000001100e02024000003014,0x3670,0,0x38d91223206ca88⟩
private theorem c69 : r69.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r70 : Entry := ⟨0x1000001100e02024000003018,0x2706,0,0xb286d2a59231958⟩
private theorem c70 : r70.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r71 : Entry := ⟨0x1000001100e02024040300010,0x6713,0,0x12a78028a3460c4⟩
private theorem c71 : r71.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r72 : Entry := ⟨0x1000001100e02024080300010,0x6703,0,0x12a6c08623420e0⟩
private theorem c72 : r72.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r73 : Entry := ⟨0x1000001100e020240c0100010,0x6271,0,0x38a9ad088176645⟩
private theorem c73 : r73.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r74 : Entry := ⟨0x1000001100e020240c0200010,0x6270,0,0xb8a86d408174668⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r75 : Entry := ⟨0x1000001100e020240c0300000,0x6740,0,0xaea2766083706e0⟩
private theorem c75 : r75.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(5,7),(5,8),(5,9),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r76 : Entry := ⟨0x100000118060200400000301c,0x5941,0,0xada44c00e168903⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r77 : Entry := ⟨0x100000118060200400000700c,0x5940,0,0xada44c00e168918⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r78 : Entry := ⟨0x10000011806020040c0300010,0x5941,0,0xada475008568d83⟩
private theorem c78 : r78.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r79 : Entry := ⟨0x10000011806020040c0304000,0x5940,0,0xada475008568d98⟩
private theorem c79 : r79.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r80 : Entry := ⟨0x100000118060201400000300c,0x5941,0,0xb9a46408e168902⟩
private theorem c80 : r80.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r81 : Entry := ⟨0x100000118060201400000500c,0x5931,0,0xae250918a16c046⟩
private theorem c81 : r81.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r82 : Entry := ⟨0x100000118060201400000600c,0x5921,0,0xae250918ecac405⟩
private theorem c82 : r82.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r83 : Entry := ⟨0x1000001180602014000007004,0x5930,0,0xae24c9c0a16e0a8⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r84 : Entry := ⟨0x1000001180602014000007008,0x5920,0,0xae24c9c0ecae428⟩
private theorem c84 : r84.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r85 : Entry := ⟨0x1000001180602014040304000,0x5913,0,0xb1a4c030a56c181⟩
private theorem c85 : r85.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r86 : Entry := ⟨0x1000001180602014080304000,0x5903,0,0xb1a50044a56e0e0⟩
private theorem c86 : r86.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r87 : Entry := ⟨0x10000011806020140c0104000,0x5912,0,0xb1a4c0308d6cc01⟩
private theorem c87 : r87.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r88 : Entry := ⟨0x10000011806020140c0204000,0x5902,0,0xb1a500448d6e620⟩
private theorem c88 : r88.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r89 : Entry := ⟨0x10000011806020140c0300000,0x5941,0,0xae24760c8568d81⟩
private theorem c89 : r89.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r90 : Entry := ⟨0x100000118060202400000101c,0x5931,0,0xae24c918a16e085⟩
private theorem c90 : r90.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r91 : Entry := ⟨0x100000118060202400000201c,0x5921,0,0xae24c918ecae405⟩
private theorem c91 : r91.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r92 : Entry := ⟨0x100000118060202400000300c,0x5940,0,0xb9a46460e168910⟩
private theorem c92 : r92.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r93 : Entry := ⟨0x1000001180602024000003014,0x5930,0,0xae2509c0a16c070⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r94 : Entry := ⟨0x1000001180602024000003018,0x5920,0,0xae2509c0ecac428⟩
private theorem c94 : r94.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩
private def r95 : Entry := ⟨0x1000001180602024040300010,0x5913,0,0xb1a50028a56e0c4⟩
private theorem c95 : r95.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(5,7),(5,8),(6,7),(6,8),(7,2),(9,6)],by decide +kernel⟩

def block20 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block20 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block20_checked (r : Entry) (h : r ∈ block20) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
