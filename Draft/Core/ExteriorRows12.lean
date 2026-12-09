module

public import Draft.Core.ExteriorCodes

@[expose] public section

/-!
# Four-port colourings on bounded exteriors

Certificate group 13 of 31. Each row records the graph,
its four deficient vertices and two to four whole-graph colourings.
-/

namespace Seven.Bounded

set_option maxRecDepth 8000
set_option maxHeartbeats 0

private def r0 : Entry := ⟨0x80080038040200000800301c,0x5714,0,0x3ac41b3883a8903⟩
private theorem c0 : r0.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r1 : Entry := ⟨0x80080038040200000800700c,0x5704,0,0x3ac41bc483a8918⟩
private theorem c1 : r1.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r2 : Entry := ⟨0x8008003804020000c8300010,0x5741,0,0xae946b00a228d83⟩
private theorem c2 : r2.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r3 : Entry := ⟨0x8008003804020000c8304000,0x5740,0,0xae946b00a228d98⟩
private theorem c3 : r3.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r4 : Entry := ⟨0x80080038040201000800300c,0x5741,0,0xae94640883a8902⟩
private theorem c4 : r4.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r5 : Entry := ⟨0x80080038040201000800500c,0x3157,1,0x3214c7590852f65191826ce⟩
private theorem c5 : r5.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r6 : Entry := ⟨0x80080038040201000800600c,0x5721,0,0x3ac5091883ac206⟩
private theorem c6 : r6.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r7 : Entry := ⟨0x800800380402010008007004,0x375,0,0x64e06e8ac0c13a5⟩
private theorem c7 : r7.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r8 : Entry := ⟨0x800800380402010008007008,0x5720,0,0x12b4c9c083ae428⟩
private theorem c8 : r8.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r9 : Entry := ⟨0x800800380402010048304000,0x1573,0,0x38cb004650c80ec⟩
private theorem c9 : r9.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r10 : Entry := ⟨0x800800380402010088304000,0x5307,0,0x2c652e0481ae2e8⟩
private theorem c10 : r10.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r11 : Entry := ⟨0x8008003804020100c8104000,0x5721,0,0xae946908a22cc01⟩
private theorem c11 : r11.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r12 : Entry := ⟨0x8008003804020100c8204000,0x5720,0,0x12b4e942222bc08⟩
private theorem c12 : r12.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r13 : Entry := ⟨0x8008003804020100c8300000,0x5741,0,0xbac45b14a228d81⟩
private theorem c13 : r13.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r14 : Entry := ⟨0x80080038040202000800101c,0x1375,0,0x64e06e52c0c13ac⟩
private theorem c14 : r14.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r15 : Entry := ⟨0x80080038040202000800201c,0x5721,0,0x12b4c91883ae405⟩
private theorem c15 : r15.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r16 : Entry := ⟨0x80080038040202000800300c,0x5740,0,0xae94644083a8910⟩
private theorem c16 : r16.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r17 : Entry := ⟨0x800800380402020008003014,0x3057,1,0x3214c74b0852f68991826f1⟩
private theorem c17 : r17.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r18 : Entry := ⟨0x800800380402020008003018,0x5720,0,0x3ac509c083ac230⟩
private theorem c18 : r18.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r19 : Entry := ⟨0x800800380402020048300010,0x5317,0,0x2c652e2081ae2c5⟩
private theorem c19 : r19.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r20 : Entry := ⟨0x800800380402020088300010,0x573,0,0x38cb002a50c80e5⟩
private theorem c20 : r20.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r21 : Entry := ⟨0x8008003804020200c8100010,0x5721,0,0x12b4e90a222bc01⟩
private theorem c21 : r21.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r22 : Entry := ⟨0x8008003804020200c8200010,0x5720,0,0xae946940a22cc08⟩
private theorem c22 : r22.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r23 : Entry := ⟨0x8008003804020200c8300000,0x5740,0,0xbac45ba0a228d88⟩
private theorem c23 : r23.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(5,8),(6,7),(6,8),(6,9),(8,3),(9,5)],by decide +kernel⟩
private def r24 : Entry := ⟨0x80201920000200400000301c,0x8614,0,0x48d62d2d5870246⟩
private theorem c24 : r24.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r25 : Entry := ⟨0x80201920000200400000700c,0x8604,0,0x48d62d655870270⟩
private theorem c25 : r25.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r26 : Entry := ⟨0x8020192000020040c0300010,0x1864,0,0x561c094c962892d⟩
private theorem c26 : r26.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r27 : Entry := ⟨0x8020192000020040c0304000,0x864,0,0x561c0968962892d⟩
private theorem c27 : r27.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r28 : Entry := ⟨0x80201920000201400000300c,0x4861,0,0x771089111c1d840⟩
private theorem c28 : r28.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r29 : Entry := ⟨0x80201920000201400000500c,0x1836,0,0x968cce52162a02e⟩
private theorem c29 : r29.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r30 : Entry := ⟨0x80201920000201400000600c,0x6128,0,0x6028b1b0076560e⟩
private theorem c30 : r30.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r31 : Entry := ⟨0x802019200002014000007004,0x836,0,0x568c4e88962c01d⟩
private theorem c31 : r31.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r32 : Entry := ⟨0x802019200002014000007008,0x8620,0,0x4a5d4982dc43230⟩
private theorem c32 : r32.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r33 : Entry := ⟨0x802019200002014040304000,0x6831,0,0x76a04e0d1359142⟩
private theorem c33 : r33.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r34 : Entry := ⟨0x802019200002014080304000,0x6830,0,0xd6a14e601353150⟩
private theorem c34 : r34.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r35 : Entry := ⟨0x8020192000020140c0104000,0x8612,0,0x9d8c031dc42604⟩
private theorem c35 : r35.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r36 : Entry := ⟨0x8020192000020140c0204000,0x8602,0,0x9d98045dc46620⟩
private theorem c36 : r36.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r37 : Entry := ⟨0x8020192000020140c0300000,0x6481,0,0xc4a773010761b42⟩
private theorem c37 : r37.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r38 : Entry := ⟨0x80201920000202400000101c,0x1836,0,0x568c4e50962c02b⟩
private theorem c38 : r38.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r39 : Entry := ⟨0x80201920000202400000201c,0x8621,0,0x4a5d4912dc43206⟩
private theorem c39 : r39.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r40 : Entry := ⟨0x80201920000202400000300c,0x4860,0,0x771089811c1d840⟩
private theorem c40 : r40.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r41 : Entry := ⟨0x802019200002024000003014,0x836,0,0x968cce8a162a035⟩
private theorem c41 : r41.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r42 : Entry := ⟨0x802019200002024000003018,0x6028,0,0x6028b1940765631⟩
private theorem c42 : r42.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r43 : Entry := ⟨0x802019200002024040300010,0x6831,0,0xd6a14e0c1353142⟩
private theorem c43 : r43.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r44 : Entry := ⟨0x802019200002024080300010,0x6830,0,0x76a04e611359150⟩
private theorem c44 : r44.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r45 : Entry := ⟨0x8020192000020240c0100010,0x8612,0,0x9d98029dc46604⟩
private theorem c45 : r45.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r46 : Entry := ⟨0x8020192000020240c0200010,0x8602,0,0x9d8c085dc42620⟩
private theorem c46 : r46.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r47 : Entry := ⟨0x8020192000020240c0300000,0x6480,0,0xc4a773010761b50⟩
private theorem c47 : r47.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,5),(9,5)],by decide +kernel⟩
private def r48 : Entry := ⟨0x80281820000200000800301c,0x8614,0,0x4a5c1b395870485⟩
private theorem c48 : r48.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(2,7),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r49 : Entry := ⟨0x80281820000200000800700c,0x8604,0,0x4a5c1bc558704a8⟩
private theorem c49 : r49.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(2,7),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r50 : Entry := ⟨0x8028182000020000c8300010,0x8461,0,0x48195b115a31cc0⟩
private theorem c50 : r50.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r51 : Entry := ⟨0x8028182000020000c8304000,0x8460,0,0x48195b815a31cc0⟩
private theorem c51 : r51.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(3,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r52 : Entry := ⟨0x80281820000201000800300c,0x8641,0,0x48d664095870481⟩
private theorem c52 : r52.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r53 : Entry := ⟨0x80281820000201000800500c,0x3861,0,0x561c5214962ca81⟩
private theorem c53 : r53.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r54 : Entry := ⟨0x80281820000201000800600c,0x2861,0,0x561c52149c1c541⟩
private theorem c54 : r54.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r55 : Entry := ⟨0x802818200002010008007004,0x6380,0,0xc4a76c600766260⟩
private theorem c55 : r55.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r56 : Entry := ⟨0x802818200002010008007008,0x2860,0,0x561d52211c1d548⟩
private theorem c56 : r56.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(2,7),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r57 : Entry := ⟨0x802818200002010048304000,0x1386,0,0x2707ad408a1026a⟩
private theorem c57 : r57.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,0),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r58 : Entry := ⟨0x802818200002010088304000,0x386,0,0x27062dc88a14255⟩
private theorem c58 : r58.HasChecks := ⟨[(1,4),(2,0),(2,1),(2,7),(3,1),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r59 : Entry := ⟨0x8028182000020100c8104000,0x6821,0,0x76a0710d1359a02⟩
private theorem c59 : r59.HasChecks := ⟨[(1,4),(2,0),(2,7),(3,0),(3,1),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r60 : Entry := ⟨0x8028182000020100c8204000,0x6820,0,0xd6a171601353a10⟩
private theorem c60 : r60.HasChecks := ⟨[(1,4),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r61 : Entry := ⟨0x8028182000020100c8300000,0x8164,0,0x48181bb0da10109⟩
private theorem c61 : r61.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,0),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r62 : Entry := ⟨0x80281820000202000800101c,0x6381,0,0xc4a76c0c0766244⟩
private theorem c62 : r62.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r63 : Entry := ⟨0x80281820000202000800201c,0x2861,0,0x561d52051c1d541⟩
private theorem c63 : r63.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r64 : Entry := ⟨0x80281820000202000800300c,0x8640,0,0x48d664415870488⟩
private theorem c64 : r64.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r65 : Entry := ⟨0x802818200002020008003014,0x3860,0,0x561c52a0962ca88⟩
private theorem c65 : r65.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r66 : Entry := ⟨0x802818200002020008003018,0x2860,0,0x561c52a09c1c548⟩
private theorem c66 : r66.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(2,7),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r67 : Entry := ⟨0x802818200002020048300010,0x1386,0,0x27062d588a1426a⟩
private theorem c67 : r67.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,0),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r68 : Entry := ⟨0x802818200002020088300010,0x386,0,0x2707ad088a10255⟩
private theorem c68 : r68.HasChecks := ⟨[(0,4),(2,0),(2,1),(2,7),(3,1),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r69 : Entry := ⟨0x8028182000020200c8100010,0x6821,0,0xd6a1710c1353a02⟩
private theorem c69 : r69.HasChecks := ⟨[(0,4),(2,0),(2,7),(3,0),(3,1),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r70 : Entry := ⟨0x8028182000020200c8200010,0x6820,0,0x76a071611359a10⟩
private theorem c70 : r70.HasChecks := ⟨[(0,4),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r71 : Entry := ⟨0x8028182000020200c8300000,0x8064,0,0x48181b94da10109⟩
private theorem c71 : r71.HasChecks := ⟨[(2,0),(2,1),(2,7),(3,0),(3,1),(4,1),(4,9),(6,9),(7,5),(7,6),(8,3),(8,5),(9,5)],by decide +kernel⟩
private def r72 : Entry := ⟨0x80401920000200400000301c,0x8514,0,0x29ca2d2e5088246⟩
private theorem c72 : r72.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(1,3),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r73 : Entry := ⟨0x80401920000200400000700c,0x8504,0,0x29ca2d665088270⟩
private theorem c73 : r73.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(1,4),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r74 : Entry := ⟨0x8040192000020040c0300010,0x8541,0,0x6a6a6d025c086c5⟩
private theorem c74 : r74.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r75 : Entry := ⟨0x8040192000020040c0304000,0x8540,0,0x6a6a6d025c086e8⟩
private theorem c75 : r75.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,1),(3,8),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r76 : Entry := ⟨0x80401920000201400000300c,0x4851,0,0x942289131745900⟩
private theorem c76 : r76.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r77 : Entry := ⟨0x80401920000201400000500c,0x3518,1,0x3029d6caa044f236008a646⟩
private theorem c77 : r77.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r78 : Entry := ⟨0x80401920000201400000600c,0x8521,0,0x2a6b091a5c0a206⟩
private theorem c78 : r78.HasChecks := ⟨[(0,2),(0,3),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r79 : Entry := ⟨0x804019200002014000007004,0x835,0,0x76a04e899a81035⟩
private theorem c79 : r79.HasChecks := ⟨[(0,2),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r80 : Entry := ⟨0x804019200002014000007008,0x8520,0,0x2a6b89825c0b230⟩
private theorem c80 : r80.HasChecks := ⟨[(0,3),(1,2),(1,3),(1,4),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r81 : Entry := ⟨0x804019200002014040304000,0x8315,0,0xc9c16829da81383⟩
private theorem c81 : r81.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,0),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r82 : Entry := ⟨0x804019200002014080304000,0x5830,0,0x16e54e6192ae0e0⟩
private theorem c82 : r82.HasChecks := ⟨[(1,4),(2,0),(2,1),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r83 : Entry := ⟨0x8040192000020140c0104000,0x8521,0,0x6a6a690a5c0a604⟩
private theorem c83 : r83.HasChecks := ⟨[(1,4),(2,0),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r84 : Entry := ⟨0x8040192000020140c0204000,0x2085,0,0x66a062d68704d41⟩
private theorem c84 : r84.HasChecks := ⟨[(1,4),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r85 : Entry := ⟨0x8040192000020140c0300000,0x8541,0,0x6a6a6d0a5c086c4⟩
private theorem c85 : r85.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,0),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r86 : Entry := ⟨0x80401920000202400000101c,0x1835,0,0x76a04e519a8102e⟩
private theorem c86 : r86.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,2),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r87 : Entry := ⟨0x80401920000202400000201c,0x8521,0,0x2a6b89125c0b206⟩
private theorem c87 : r87.HasChecks := ⟨[(0,2),(0,3),(0,4),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r88 : Entry := ⟨0x80401920000202400000300c,0x4850,0,0x942289831745900⟩
private theorem c88 : r88.HasChecks := ⟨[(0,2),(0,3),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r89 : Entry := ⟨0x804019200002024000003014,0x3508,1,0x3029d6d1a044f2a6008a670⟩
private theorem c89 : r89.HasChecks := ⟨[(0,2),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r90 : Entry := ⟨0x804019200002024000003018,0x8520,0,0x2a6b09c25c0a230⟩
private theorem c90 : r90.HasChecks := ⟨[(0,3),(0,4),(1,2),(1,3),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r91 : Entry := ⟨0x804019200002024040300010,0x5831,0,0x16e54e0d92ae142⟩
private theorem c91 : r91.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,0),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r92 : Entry := ⟨0x804019200002024080300010,0x8305,0,0xc9c16845da81398⟩
private theorem c92 : r92.HasChecks := ⟨[(0,4),(2,0),(2,1),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r93 : Entry := ⟨0x8040192000020240c0100010,0x2185,0,0x66a062ba8704d48⟩
private theorem c93 : r93.HasChecks := ⟨[(0,4),(2,0),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r94 : Entry := ⟨0x8040192000020240c0200010,0x8520,0,0x6a6a69425c0a620⟩
private theorem c94 : r94.HasChecks := ⟨[(0,4),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩
private def r95 : Entry := ⟨0x8040192000020240c0300000,0x8540,0,0x6a6a6d425c086e0⟩
private theorem c95 : r95.HasChecks := ⟨[(2,0),(2,1),(3,0),(3,1),(3,8),(4,1),(4,9),(6,9),(7,2),(7,5),(7,6),(8,6),(9,5)],by decide +kernel⟩

def block12 : List Entry := [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,r93,r94,r95]

private theorem checked : allChecked block12 := ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,True.intro⟩

theorem block12_checked (r : Entry) (h : r ∈ block12) : r.HasChecks :=
  allChecked_mem checked h

end Seven.Bounded
