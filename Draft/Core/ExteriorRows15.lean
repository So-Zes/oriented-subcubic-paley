module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 16 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0xc00001180600014000007008,0x6920,0,0xae258980ed55818⟩
private theorem c0 : r0.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r1 : Entry := ⟨0xc00001180600014040304000,0x6913,0,0xb1a48030a56a0c4⟩
private theorem c1 : r1.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r2 : Entry := ⟨0xc00001180600014080304000,0x6903,0,0xb1a58084a56b188⟩
private theorem c2 : r2.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r3 : Entry := ⟨0xc000011806000140c0104000,0x6912,0,0xb1a480308d6a604⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0xc000011806000140c0204000,0x6902,0,0xb1a580448d6bc08⟩
private theorem c4 : r4.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0xc000011806000140c0300000,0x4916,0,0xa500b62ca42dac0⟩
private theorem c5 : r5.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0xc0000118060002400000101c,0x6931,0,0xae258910a16b046⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0xc0000118060002400000201c,0x6921,0,0xae258910ed55803⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0xc0000118060002400000300c,0x4906,0,0xa880ad64a42d300⟩
private theorem c8 : r8.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r9 : Entry := ⟨0xc00001180600024000003014,0x6930,0,0xae248980a16a070⟩
private theorem c9 : r9.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r10 : Entry := ⟨0xc00001180600024000003018,0x6920,0,0xae248980ed52818⟩
private theorem c10 : r10.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r11 : Entry := ⟨0xc00001180600024040300010,0x6913,0,0xb1a58030a56b181⟩
private theorem c11 : r11.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r12 : Entry := ⟨0xc00001180600024080300010,0x6903,0,0xb1a48084a56a0e0⟩
private theorem c12 : r12.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r13 : Entry := ⟨0xc000011806000240c0100010,0x6912,0,0xb1a580308d6bc01⟩
private theorem c13 : r13.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r14 : Entry := ⟨0xc000011806000240c0200010,0x6902,0,0xb1a480848d6a620⟩
private theorem c14 : r14.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r15 : Entry := ⟨0xc000011806000240c0300000,0x4906,0,0xa500b664a42db80⟩
private theorem c15 : r15.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,8),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r16 : Entry := ⟨0xc00001280200010000005004,0x1650,2,0x2066c222068d118⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(1,2),(1,4),(4,0),(5,7),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r17 : Entry := ⟨0xc00001280200010000304000,0x1650,1,0x20acd198c1a2c5c18445198⟩
private theorem c17 : r17.HasChecks := ⟨[(1,4),(2,0),(2,1),(4,0),(5,7),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r18 : Entry := ⟨0xc00001280200020000001014,0x1506,2,0x408d052c8812159⟩
private theorem c18 : r18.HasChecks := ⟨[(0,2),(0,4),(1,2),(4,1),(5,7),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r19 : Entry := ⟨0xc00001280200020000300010,0x651,1,0x20acd183c1a2c5198445183⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(4,1),(5,7),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r20 : Entry := ⟨0xc0000128060000400000301c,0x6814,0,0x77281b3b1540903⟩
private theorem c20 : r20.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r21 : Entry := ⟨0xc0000128060000400000700c,0x6804,0,0x77281bc71540918⟩
private theorem c21 : r21.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r22 : Entry := ⟨0xc000012806000040c0300010,0x6814,0,0xd5a224371540d83⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0xc000012806000040c0304000,0x6804,0,0xd5a224a71540d98⟩
private theorem c23 : r23.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0xc0000128060001400000300c,0x6841,0,0x95a2640b1540902⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0xc0000128060001400000500c,0x6831,0,0x772909181d62046⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0xc0000128060001400000600c,0x6821,0,0x772909181d61803⟩
private theorem c26 : r26.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0xc00001280600014000007004,0x6830,0,0x7729498111760a8⟩
private theorem c27 : r27.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0xc00001280600014000007008,0x8602,1,0x23ace4297b2810a53673230⟩
private theorem c28 : r28.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0xc00001280600014040304000,0x6831,0,0x77290b141d620c4⟩
private theorem c29 : r29.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0xc00001280600014080304000,0x6830,0,0xd626cd431543188⟩
private theorem c30 : r30.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0xc000012806000140c0104000,0x1682,0,0x7590046867062c⟩
private theorem c31 : r31.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0xc000012806000140c0204000,0x2608,0,0x405d32650673b50⟩
private theorem c32 : r32.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r33 : Entry := ⟨0xc000012806000140c0300000,0x8461,0,0x69116b0254096c5⟩
private theorem c33 : r33.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r34 : Entry := ⟨0xc0000128060002400000101c,0x6831,0,0x772949111176085⟩
private theorem c34 : r34.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r35 : Entry := ⟨0xc0000128060002400000201c,0x8612,1,0x23ace40d7b2810353673206⟩
private theorem c35 : r35.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r36 : Entry := ⟨0xc0000128060002400000300c,0x6840,0,0x95a264431540910⟩
private theorem c36 : r36.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r37 : Entry := ⟨0xc00001280600024000003014,0x6830,0,0x772909c01d62070⟩
private theorem c37 : r37.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r38 : Entry := ⟨0xc00001280600024000003018,0x6820,0,0x772909c01d61818⟩
private theorem c38 : r38.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r39 : Entry := ⟨0xc00001280600024040300010,0x6831,0,0xd626cd0b1543181⟩
private theorem c39 : r39.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r40 : Entry := ⟨0xc00001280600024080300010,0x6830,0,0x77290ba01d620e0⟩
private theorem c40 : r40.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r41 : Entry := ⟨0xc000012806000240c0100010,0x2618,0,0x405d322d0673b42⟩
private theorem c41 : r41.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r42 : Entry := ⟨0xc000012806000240c0200010,0x682,0,0x759002a8670625⟩
private theorem c42 : r42.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r43 : Entry := ⟨0xc000012806000240c0300000,0x8460,0,0x69116b0254096e8⟩
private theorem c43 : r43.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,7),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r44 : Entry := ⟨0xc0000130060000400000301c,0x7416,0,0x290b6b262a09280⟩
private theorem c44 : r44.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r45 : Entry := ⟨0xc0000130060000400000700c,0x7406,0,0x290b6b262a09280⟩
private theorem c45 : r45.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r46 : Entry := ⟨0xc000013006000040c0300010,0x6714,0,0xcea2362f2340b46⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r47 : Entry := ⟨0xc000013006000040c0304000,0x6704,0,0xcea236672340b70⟩
private theorem c47 : r47.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r48 : Entry := ⟨0xc0000130060001400000300c,0x6174,0,0x70a012a70158689⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0xc0000130060001400000500c,0x3671,0,0x18d85215a06ca81⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0xc0000130060001400000600c,0x2716,0,0x3286d2361231943⟩
private theorem c50 : r50.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0xc00001300600014000007004,0x3670,0,0x58d992a1a06da60⟩
private theorem c51 : r51.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0xc00001300600014000007008,0x2706,0,0x528792a61235958⟩
private theorem c52 : r52.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0xc00001300600014040304000,0x6713,0,0xd2a6c0332341142⟩
private theorem c53 : r53.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0xc00001300600014080304000,0x6730,0,0x8ea34e632343150⟩
private theorem c54 : r54.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0xc000013006000140c0104000,0x6271,0,0x78a92d190174645⟩
private theorem c55 : r55.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0xc000013006000140c0204000,0x7062,1,0x136762136b1b408a260e021⟩
private theorem c56 : r56.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0xc000013006000140c0300000,0x6741,0,0x8ea2760f2340b42⟩
private theorem c57 : r57.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0xc0000130060002400000101c,0x3671,0,0x58d99215a06da44⟩
private theorem c58 : r58.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0xc0000130060002400000201c,0x2716,0,0x528792361235943⟩
private theorem c59 : r59.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0xc0000130060002400000300c,0x6074,0,0x70a012370158689⟩
private theorem c60 : r60.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0xc00001300600024000003014,0x3670,0,0x18d852a1a06ca88⟩
private theorem c61 : r61.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0xc00001300600024000003018,0x2706,0,0x3286d2a61231958⟩
private theorem c62 : r62.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0xc00001300600024040300010,0x6731,0,0x8ea34e0f2343142⟩
private theorem c63 : r63.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0xc00001300600024080300010,0x6703,0,0xd2a6c0872341150⟩
private theorem c64 : r64.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0xc000013006000240c0100010,0x7162,1,0x1367621a6b1b4046260e00c⟩
private theorem c65 : r65.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0xc000013006000240c0200010,0x6270,0,0x78a92dc10174668⟩
private theorem c66 : r66.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0xc000013006000240c0300000,0x6740,0,0x8ea276632340b50⟩
private theorem c67 : r67.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(5,8),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0xc0000138020000400000301c,0x5814,0,0xb7441b3991a8903⟩
private theorem c68 : r68.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0xc0000138020000400000700c,0x5804,0,0xb7441bc591a8918⟩
private theorem c69 : r69.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0xc000013802000040c0300010,0x8154,0,0xc9520bb5d44090d⟩
private theorem c70 : r70.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0xc000013802000040c0304000,0x8054,0,0xc9520bb5d440929⟩
private theorem c71 : r71.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0xc0000138020001400000300c,0x5814,0,0xb5941d2591a8902⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0xc0000138020001400000500c,0x5831,0,0x1634891891aa046⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0xc0000138020001400000600c,0x5821,0,0x163489189d2a803⟩
private theorem c74 : r74.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0xc00001380200014000007004,0x5830,0,0xb635898091ab070⟩
private theorem c75 : r75.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0xc00001380200014000007008,0x5820,0,0xb63589809d2d818⟩
private theorem c76 : r76.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0xc00001380200014040304000,0x5831,0,0x16344d08942a0c4⟩
private theorem c77 : r77.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0xc00001380200014080304000,0x5830,0,0xb5958d40942b188⟩
private theorem c78 : r78.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0xc000013802000140c0104000,0x1582,0,0x274ac050078a62c⟩
private theorem c79 : r79.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0xc000013802000140c0204000,0x582,0,0x274b40280789625⟩
private theorem c80 : r80.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0xc000013802000140c0300000,0x8451,0,0x89036b0353016c5⟩
private theorem c81 : r81.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0xc0000138020002400000101c,0x5831,0,0xb635891091ab046⟩
private theorem c82 : r82.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r83 : Entry := ⟨0xc0000138020002400000201c,0x5821,0,0xb63589109d2d803⟩
private theorem c83 : r83.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r84 : Entry := ⟨0xc0000138020002400000300c,0x5804,0,0xb5941d2591a8910⟩
private theorem c84 : r84.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r85 : Entry := ⟨0xc00001380200024000003014,0x5830,0,0x163489c091aa070⟩
private theorem c85 : r85.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r86 : Entry := ⟨0xc00001380200024000003018,0x5820,0,0x163489c09d2a818⟩
private theorem c86 : r86.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r87 : Entry := ⟨0xc00001380200024040300010,0x5831,0,0xb5958d08942b181⟩
private theorem c87 : r87.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r88 : Entry := ⟨0xc00001380200024080300010,0x5830,0,0x16344d40942a0e0⟩
private theorem c88 : r88.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r89 : Entry := ⟨0xc000013802000240c0100010,0x1582,0,0x274b4044078962c⟩
private theorem c89 : r89.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r90 : Entry := ⟨0xc000013802000240c0200010,0x582,0,0x274ac088078a625⟩
private theorem c90 : r90.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r91 : Entry := ⟨0xc000013802000240c0300000,0x8450,0,0x89036b0353016e8⟩
private theorem c91 : r91.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(5,7),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r92 : Entry := ⟨0xc0000138040000400000301c,0x7154,0,0xc95206b6cac048d⟩
private theorem c92 : r92.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(5,8),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r93 : Entry := ⟨0xc0000138040000400000700c,0x7054,0,0xc95206b6cac04a9⟩
private theorem c93 : r93.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(5,8),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r94 : Entry := ⟨0xc000013804000040c0300010,0x5714,0,0xae94362d83a86c5⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,8),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩
private def r95 : Entry := ⟨0xc000013804000040c0304000,0x5704,0,0xae94366583a86e8⟩
private theorem c95 : r95.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(5,8),(6,7),(6,8),(6,9),(7,2),(9,4),(9,5)],by decide +kernel⟩

def block15 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block15 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block15_checked (r : Entry) (h : r ∈ block15) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
