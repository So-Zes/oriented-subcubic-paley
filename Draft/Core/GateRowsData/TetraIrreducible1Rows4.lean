module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible1Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible1Rows4

def input0 : Chunk := ⟨7,
      wordBlock 12 60 0x4654755ad6566666b174988b89b8ab95ba5cb09b0bb13ba4c8dca4ca5cd2d2a31133146246a6ab71374b88c89ca75a8dba5c66cd6d1e3a554b6757958d6aceb1ecabd630f615b1ad3a45496766898d2a64b1bcadd1268ba65d16 ++
      wordBlock 12 16 0x8eab31c9c3953ad5638ce8f6ae2d510d614b1a52f631e336⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible1Modes.m374.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨8,
      wordBlock 12 60 0x4c9636711af1b11b13c2dca5d5c3313915625aa6ab71374b8cc95ca8dad5ae5af5c8eca6cd60f115c1aa2353a254b54c81e8d18d58d6cabd11d130f50f615b2363a442d54968968e7917928d2ac9accb1bcadd62d6423168bacd ++
      wordBlock 12 5 0xa1ed2b11b431435⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible1Modes.m374.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨10,
      wordBlock 12 59 0x40d6b182a8ab95bb09c2dd5c3315aa6536ab71395cb0db15ba5c66d4ed56d5e15c1aa2353a23a33a542b54b54c54e79581ea66cabd13d6315b15e1ab1ad23642d54967668979281ba63a64b1bd12d15d6442a68b79381cd66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible1Modes.m374.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨14,
      wordBlock 12 60 0x3665ad632a1ba1cba3c2cc2d40a43266374b78b7a381482c95cad5ae5b15ba5c8eca6d4ed56d5e15c2323a33a542c54b54c54e79581e8d58d6a66aced630f615b15e1ad23642d67668e79281ba63a64b1bcadd12d15d6481cd66 ++
      wordBlock 12 6 0x7ad89e19b1a522c2f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible1Modes.m374.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨15,
      wordBlock 12 52 0x8f0a1b0e888c8acd4e0f215c3a542c54b54c54e67068868c79079479581e8d6ac8acaaceb1eca8d10d630f615b15e1ad2363a03a467267681b8d08d2a63a64caccadd12d640f01a881ca65d16d66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible1Modes.m374.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨16,
      wordBlock 12 60 0x3a84705605ad6368a8a5ca8cba4c2dc8cca4cd51701901a074b88c89c8ac994ad5ae5ba5c8eca6cd61ac3a554b67068c79079479581e8d58d6a60aceca8d10d60d630f615b1ad2363a03a442d54868ea64b1bcaccad1a868ba65 ++
      wordBlock 12 4 0x8f6d5b330360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible1Modes.m374.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨17,
      wordBlock 12 60 0x63674a78a8c88ca8f08f2992ba4c2dd4ad4cd5c0700c80d00e84724ca8cc95c994ad5ae5c8eca6cd6d1e0f215c1ac54c67079481ea60a66ac8acaaceb1ed100f62363a442d67267668e7928d08d2acccadd12d640f054a8d4d16 ++
      wordBlock 12 14 0x56489e11e22631031631e3303363ac4604684704c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible1Modes.m374.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨18,
      wordBlock 12 60 0x8ca8f08f295b992a1bc2dcd2d2d0d00e814816017040a4324724ca74b78b7a3b15ba5c66cd6d1e2323a33a554b6706887958d6a60a66ac8acaaceb1eca8d60d630f615b1ad42d54867267679281b8d08d2b1bd12d150f068bd16 ++
      wordBlock 12 7 0x31e56081283288888b8a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible1Modes.m374.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨19,
      wordBlock 12 60 0x56065666674e89b8a895ba1ca5cba4c2cc64d4cd5c0a81481601704ca66374b8cc95c994c66d4ed56d5e0f215c1ac42c54e68879481ea66acaca8d10d6315b15e2363a454867679281b8d2a63a64accb1bd6454a68b81c8d4d66 ++
      wordBlock 12 6 0xca311b22422c310330⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible1Modes.m374.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨20,
      wordBlock 12 60 0x8888a8a1ba5ca8cba4cd2d2dd4ad4cd5c0700a81901a040a4324ca78b7a38ac8cc95c994b15ba50f215c1ac2323a554c67068868c790794795a60acaca81ad3a03a442d79281b8d2a64accb1bcaccadd12d15d641a854a8d4a65 ++
      wordBlock 12 7 0x5640ad3644705ad632832⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible1Modes.m374.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨21,
      wordBlock 12 55 0x3363603ac560a5ccd21701a047274b88c89c8ac994c66cd6d1e3a554b67068868c7907947958d6a60ac8acaaceb1eca8d10d60d630f615b1ad3a03a45486726768d08d2a64b1bcaccadd120f01a868ba65d16⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : TetraIrreducible1Modes.m374.check models[0]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨22,
      wordBlock 12 60 0x3943ac5606366b688888b89b8a88f295ba8bad4b0bba4c2dca5d4cd5c0a81481601704ca74b8cc95c994ad5ae5c8eca6cd60f215c1ac79481eacaaceca8d10d60d630f615b2363a442d54868e7928d2accb1bcadd6454a68b8d4 ++
      wordBlock 12 20 0x2a6aa35726a35ac8f6a1ea88a8eaf2af6b08b10d280d611b2f6310330360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : TetraIrreducible1Modes.m374.check models[0]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨23,
      wordBlock 12 60 0x8328f08f2ad4c2dd2dd4ad4cd52d5c0700d00e84724ca78b7a38cc95c994b15ba5c66cd6d1e0f215c1ac2323a33a554c670794795a60a66ac8acaaceb1e0f61ad3a442d67267679281b8d08d2accb1bd12d15d640f054a8d4d16 ++
      wordBlock 12 4 0x56446047074a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : TetraIrreducible1Modes.m374.check models[0]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨24,
      wordBlock 12 60 0x88888b8a895ba1ca8bc2cc2dc64d2d0a814816017040a43266374b7a381482c95cb15ba5c66d4ed56d5e15c2323a33a542c54b54c54e68879581ea66ca8d6315b15e1ad23642d54867679281ba63a64b1bd12d15d6468b81cd66 ++
      wordBlock 12 7 0x46c6541a31a53305ad712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : TetraIrreducible1Modes.m374.check models[0]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨25,
      wordBlock 12 60 0xa1ba1ca8cad4c2cc8cd5c0a81901a04ca6638ac8cc95c994ba5c66d4ed5e0f215c1ac3a542c54b54c54e67068868c79079479581eacaca8d6315b15e1ad2363a03a467679281b8d2a63a64acccaccadd641a854a81c8d4a65d66 ++
      wordBlock 12 5 0x3663a8465656888⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : TetraIrreducible1Modes.m374.check models[0]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨26,
      wordBlock 12 60 0x8328a8a1ba5ca8cba4c2dc8ccd5d2d0700a81901a040a43278b7a388c89c8ac994ae5b15ba5c8eca6cd61ac2323a567068868c79079479581e8d58d6a60aceca80f61ad2363a03a442d68e79281ba64b1bcaccadd12d151a8a65 ++
      wordBlock 12 9 0x6546550d54604705a85ad636712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : TetraIrreducible1Modes.m374.check models[0]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨27,
      wordBlock 12 60 0x63665274e8f08f295ba1ba1cc2cc2d0700e866374b81482c95cad5ae5c8eca6d1ed4ed5e0f215c42c54b54c54e67081e8d6a66ac8acaaceb1ed10d630f615b15e23642d67267668e81b8d08d2a63a64cadd12d640f081cd16d66 ++
      wordBlock 12 13 0x46c6ad89eaf2b0a22c31031e330336364460468⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : TetraIrreducible1Modes.m374.check models[0]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨42,
      wordBlock 12 60 0x14e2f6431af1cd52192212292f141a4325aa81482c83495ca8daf5b0db15c8ecd6d4ed560f115c1aa3a242c54c54e67468d7958198d18d58d6aceb1aca90f50f623423642967668968e79281aa64ac9d12d15d6423142a81cacd ++
      wordBlock 12 2 0x56488e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : TetraIrreducible1Modes.m374.check models[0]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨43,
      wordBlock 12 60 0xa5cba4c62d1ad2ad5c0700c80d019046246a4724ca82c83488c89c8ac95ca75a8dcd6d4ed560f215c1ac42c54c54e67068868c68d7907947958d6a62ac8acaaceb1ad100f62342363a46726768d08d2a64cacd12d640f081cd16 ++
      wordBlock 12 14 0x436a5a3303643ac6366627168888ca8f08f2990a1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : TetraIrreducible1Modes.m374.check models[0]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨44,
      wordBlock 12 60 0x6b6749888a5cba4ca414817019022122931131933136188c89c8ac994a75a8dad5af5c8ecd60f11591ac23567067467568d7907947958198d18d58d6aceca9d10d11d610f50f62363a442954854968968ea64ac9b19cac231acd ++
      wordBlock 12 7 0x6a12a98a93ac4cd6366a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : TetraIrreducible1Modes.m374.check models[0]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨45,
      wordBlock 12 57 0x3acd2a3a94725625aa8cc95ca8dad5af5c8ecd615915a15c1a91aa1ac2353a254c67068d794819a62b1aca9d10d610f50f62363a442954967267668968e7917928d08d2ac9accd12d62d640f02313a154a8d4acdd16⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : TetraIrreducible1Modes.m374.check models[0]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨46,
      wordBlock 12 60 0x8f08f2992a89c2ac62d1ad2a0700c80d014817031131933136141a43246246a4724ca5aab0db15cd60f21591aa2322353a26706887958d6a62ac8acaaceb1aca9d610f654854967267668979281a8d08d2b19d12d150f042ad16 ++
      wordBlock 12 9 0xc881954c86a97a27aa82a8888c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : TetraIrreducible1Modes.m374.check models[0]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨47,
      wordBlock 12 59 0x8888f295aa1cb11c643113193913a94ca55a5625aa8348f495c994d4e0f10f20f415915a15c1a91aa1ac3a242c6746887948d1acaca9d10d11d612342363a45485496766897917928d2a64ac9accb19d62d643a154a81c8d4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : TetraIrreducible1Modes.m374.check models[0]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨48,
      wordBlock 12 51 0xc2a36141a55a8cc95ca8db0db150f10f20f415915a15c1a91aa1ac2322353a254c67067467568868c68d7948d1acab1ad613a454979179281a8d2a64ac9acccacd12d15d62d643a142a54a8d4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : TetraIrreducible1Modes.m374.check models[0]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨49,
      wordBlock 12 60 0x8888f2ba4c62ca4d1ad2a0d014817019031131933136146246a4724ca88c89c8ac994a75a8dcd60f21591ac67068868c68d7907947958d6a62ac8acaaceb1aca9d10d610f63a45485496726766898d08d2a64b19cacd120f0d16 ++
      wordBlock 12 4 0x3363ac5616a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : TetraIrreducible1Modes.m374.check models[0]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨50,
      wordBlock 12 56 0x8353103ac4356363913a95625aa8cc8f495ca8dad5af5c8ecd60f115915a15c1a91aa1ac2353a268d7948198d1ca9d10d11d610f50f62363a442954854968968e7917928d2ac9accb19d62d642313a154a8d4acd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : TetraIrreducible1Modes.m374.check models[0]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨51,
      wordBlock 12 56 0x7168f0ad4c2ad2a0703613913a941a55a8cc8f495cb0db15cd60f215915a15c1a91aa1ac2322353a254c670794a62acab1ad610f63a454967267679179281a8d08d2ac9accd12d15d62d640f03a142a54a8d4d16⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : TetraIrreducible1Modes.m374.check models[0]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨52,
      wordBlock 12 60 0x7a27aa832888992a1ca5ca74a89b11c2ac2cc64d1ad2ad5c14817031131933136140a41a4325aa81482c83495cb0db15d4ed5615915c1aa3a242c674688795b1aca9d6123423654854967668979281aa64b19d12d15d6442a81c ++
      wordBlock 12 20 0x2a951a80c8741a2395474476959a76ba2c8814e19522c3103305616a974e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : TetraIrreducible1Modes.m374.check models[0]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨53,
      wordBlock 12 56 0x8888f295aa1c3613913a955a5625aa8ac8cc8f4a75a8dd4e0f10f20f415915a15c1a91aa1ac3a242c54c67067467568868c68d7948d1acad612342363a45496767917928d2a64ac9acccacd62d643a154a81c8d4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : TetraIrreducible1Modes.m374.check models[0]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨54,
      wordBlock 12 60 0x636888a5cca40701902192212292f141a4325aa89c8ac994a75a8dad5af5b0db15c8ecd60f11aa1ac2353a267067467568d7907947958198d18d58d6aceb1aca90f50f62363a442968968e79281aa64ac9cacd12d1523142aacd ++
      wordBlock 12 1 0x335⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : TetraIrreducible1Modes.m374.check models[0]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span374 : TetraIrreducible1Modes.m374.Ranked models[0]! TetraPrefixes.p21 3 33 :=
  (((((ModeRow.Ranked.leaf (j:=3) (ids:=TetraPrefixes.p21) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=4) (ids:=TetraPrefixes.p21) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=5) (ids:=TetraPrefixes.p21) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=TetraPrefixes.p21) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=7) (ids:=TetraPrefixes.p21) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=8) (ids:=TetraPrefixes.p21) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=9) (ids:=TetraPrefixes.p21) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=10) (ids:=TetraPrefixes.p21) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=11) (ids:=TetraPrefixes.p21) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=TetraPrefixes.p21) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=13) (ids:=TetraPrefixes.p21) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=14) (ids:=TetraPrefixes.p21) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=15) (ids:=TetraPrefixes.p21) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=16) (ids:=TetraPrefixes.p21) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=17) (ids:=TetraPrefixes.p21) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=18) (ids:=TetraPrefixes.p21) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=19) (ids:=TetraPrefixes.p21) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=20) (ids:=TetraPrefixes.p21) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=TetraPrefixes.p21) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=22) (ids:=TetraPrefixes.p21) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=TetraPrefixes.p21) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=24) (ids:=TetraPrefixes.p21) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=25) (ids:=TetraPrefixes.p21) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=26) (ids:=TetraPrefixes.p21) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=TetraPrefixes.p21) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=28) (ids:=TetraPrefixes.p21) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=29) (ids:=TetraPrefixes.p21) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=30) (ids:=TetraPrefixes.p21) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=31) (ids:=TetraPrefixes.p21) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=32) (ids:=TetraPrefixes.p21) input29 (by decide +kernel) h29))))))


end Seven.GateBits.TetraIrreducible1Rows4
