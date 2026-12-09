module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible0Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible0Rows0

def input0 : Chunk := ⟨0,
      wordBlock 12 60 0x6516616aa6b281081888a8aa8cb8d3a59a71b0cb14c8aca2d1cd2c3a05486727918d0accb19cacd6278eae3d5568ea63d150f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d6467168a796a61acbb1ccaad14d65 ++
      wordBlock 12 40 0x3a23ac54c5616886b17947a27aa8d18f2a5ca60acaad1af1b0bd10d2ad4cd5cd610ce163195795aced6322023031431c3963a640842846147154d565⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible0Modes.m125.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 12 60 0xcacd2ad4cd54d5cd620ce16319568ea63d152313a142a54a68b81c8d4a65d160f10f215915c1aa1ac3a23a554b54c6887948d18d6a60acad10d61795aced630f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d64 ++
      wordBlock 12 60 0xac8af6b10b18c88ca8d13d1bd59d5bd600d21491a43923953a346454e5635646647a48898c98ce8d5ad2b12c89d490d614b1a53103a03ac4605485595616566726b178a7917a27aa8888ca8d08f2a5caccad1ae1af1b0bb19ca5 ++
      wordBlock 12 7 0x22d41b670790819836a66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible0Modes.m131.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 12 42 0x38654578e8c3ae3d5532344e695895a4ed233344696516b289aa59b0cca2d2c67268e791a63accb19cacd15d623204486917b2890a4cad9d22d6c64eb23c95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible0Modes.m150.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 12 60 0x68a7967b28038188828908d38daa61acbad9d14d65d6c3223233b544c44e56b64c6957b58918958dea4eadeb22c91d23d6b0f515e1ab68e791a63accd15d620eb17519e65178eae3b0cca2d550de16b1b564e691a4cb23c95d22 ++
      wordBlock 12 55 0xb18ca8ca96b5a5ed2b0dd16e1b33343b044d46956889389a8d8b21c940e315518e6a2a51d0c0ce16319521e2353a242b43554c7a281e82b8d1ad1d4c0f315d1ae2062303043203a63b440542844144854d569⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible0Modes.m151.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 12 49 0x56c6488d9b20c903855438c63b44055698038da303446674795885aceb1aca9d633223233b544c44e56b64c6957b58918958dea4eadeb22c91d23d6b0de16b1b564e691a4cb23c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible0Modes.m156.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 12 60 0xd15d4cd6222340e6b578c815a5eae2d2bd512063203b44054485697b28038908daad9d6c2353a242b54c79581e8d1aced633223233b544c44e56b64c6957b58918958dea4eadeb22c91d23d6b0de16b1b564e691a4cb23c95d22 ++
      wordBlock 12 60 0x693a4dd260d114c1a222b3953a341e54e56367568c8358ce8d5a62b1ecabd110d90da16916c1b21b42032053b240340656c6486907b48058068d9a48adab20c90d20d690ce0f515e1631951ab21e43568e7917a282ba63accad1 ++
      wordBlock 12 14 0x3a554b6708858c28d6b18ca83114626ab88ca75d1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible0Modes.m157.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 12 60 0xd54d61d6268e795a63aced15d6330838c4505516998a08e2a6cd320d614b1a53103943ac4605595617a27aa8888ca8f2ad1af1d4cd5c20e4158230ce1631950f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d64 ++
      wordBlock 12 60 0x56057182b8a88c88ea8f18f6a74d1a30e4558a30d514e1a33123923954645635647a48898c98cead2d490f10f215915c1aa1ac3a23a554854b54c6566726886b178a7917948d08d18d6a5ca60acaaccae1b0bb19ca5cacd10d2a ++
      wordBlock 12 6 0x39039c3ad43547055c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible0Modes.m203.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 12 44 0x4058038908da3223b544c56b64c7b58918958deadeb22c91d6b0ce1631956466a9a74b03c85d1a0c614318565e699a6cb2bcb5d320de16b1b564e691a4cb23c95d22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible0Modes.m228.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 12 60 0xd15d62d632063203b44054485697b28038908daad9d6c3223233b544c44e56b64c6957b58918958dea4eadeb22c91d23d6b0ce16319521e4357a282bad1d4c20e38c41555165e8238e2b2bcb50de16b1b564e691a4cb23c95d22 ++
      wordBlock 12 51 0x6a9a74d1a0d114c1a222b41e6626b5835a5eb11c8cd2b0c614318530845069979a8a0a6cae9d32d7420c30e41145569e8228a3a6bd350f515e1ab2353a242b54c68e79179581e8d1a63accace⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible0Modes.m229.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 12 60 0x44c56956c64864a64c6906967b18918d98daa48a4badcb20b21b22c90c91c94d20d25d6a32344e695895a4ed230f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d643204486917b2890a4cad9d22d6c64eb23c95 ++
      wordBlock 12 44 0x3b056856b8d88de15c1aa1ac3a03a554854b6726888d08d18d6a60acab19cacd10d613644c968e712795992a63a89acec64d15d630d90de16b16c1b21b53223b23b4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible0Modes.m311.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span125 : TetraIrreducible0Modes.m125.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input0 (by decide +kernel) h0)

theorem span131 : TetraIrreducible0Modes.m131.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input1 (by decide +kernel) h1)

theorem span150 : TetraIrreducible0Modes.m150.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input2 (by decide +kernel) h2)

theorem span151 : TetraIrreducible0Modes.m151.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input3 (by decide +kernel) h3)

theorem span156 : TetraIrreducible0Modes.m156.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input4 (by decide +kernel) h4)

theorem span157 : TetraIrreducible0Modes.m157.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input5 (by decide +kernel) h5)

theorem span203 : TetraIrreducible0Modes.m203.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input6 (by decide +kernel) h6)

theorem span228 : TetraIrreducible0Modes.m228.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input7 (by decide +kernel) h7)

theorem span229 : TetraIrreducible0Modes.m229.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input8 (by decide +kernel) h8)

theorem span311 : TetraIrreducible0Modes.m311.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input9 (by decide +kernel) h9)


end Seven.GateBits.TetraIrreducible0Rows0
