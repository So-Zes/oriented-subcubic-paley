module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible2Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible2Rows0

def input0 : Chunk := ⟨0,
      wordBlock 12 21 0x1b02d0362602764884ad91091b2644896c96ce6d2912b49b63b64d92d95da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible2Modes.m500.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 12 55 0x2744a991891a3644c99920f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d6401b02d0362602764884ad6f16f26f691091bb5bb5cb61daadacdad2644896c96ce6d2912b49b63b64d92d95da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible2Modes.m527.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 12 60 0x4a84a95696ca6d66f27b28038908da90290391091391891aad9b4bb59b61d6cd94da5dac3223233b544c44e56b64c6957b58918958dea4eadeb22c91d23d6b01e02b0350de16b1b564e6916ce6d1a4cb23b4cb63c95d22d95da2 ++
      wordBlock 12 32 0xda1691b43a242b54c68e79181e8d1a63accd15d6260ea23c152062442462602662702743203b440544848148548848d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible2Modes.m553.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 12 30 0x1b02d0362602764884ad6f16f26f691091bb5bb5cb61daadacdad2644896c96ce6d2912b49b63b64d92d95da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : TetraIrreducible2Modes.m572.check models[0]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 12 30 0x1b02d0362602764884ad6f16f26f691091bb5bb5cb61daadacdad2644896c96ce6d2912b49b63b64d92d95da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : TetraIrreducible2Modes.m578.check models[0]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 12 60 0x2302442462602662702743043a642844148148548848d4a84a954d68a6ca6d66f27968188828d390290391091391891aa61acbb4bb59b61d14d65d94da5dac0f515e1ab68e791a63accd15d6201e02b0356ce6d1b4cb63d95da2 ++
      wordBlock 12 60 0x1a33633a34ce54e67568c8d5995a62b1eba2cabcd1d1126226348c48e6cc6f591191591eb5eb62d91dab0ce16319521e2353a242b43554c79581e82b8d1acead1d4cd630750ab11e71174ea8cba3c62cd501d02e0330f315d1ae ++
      wordBlock 12 19 0x6a9a74ca8d1a0d314d1a631446168283088aa41d043a05488d00d514e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : TetraIrreducible2Modes.m583.check models[0]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 12 60 0xd15d4cd623634ce63574c995a1eba2c2bcd101d02e03324424626026627027448148548848d4a84a96ca6d66f290290391091391891ab4bb59b61d94da5dac2353a242b54c79581e8d1aced6301e02b0356ce6d1b4cb63d95da2 ++
      wordBlock 12 58 0x31146288c3a354e68c8d5a62a8cc62d112813614ca502713844994a8dc662622752d148c48e4ab5a262b6cc6f576391191591e94ca35b5eb62b95c1ecced91dab0ce0f515e1631951ab21e43568e7917a282ba63accad1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : TetraIrreducible2Modes.m589.check models[0]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 12 60 0x3644c99920f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d6401b02d0362602764884ad6ca6d16d66f16f26f691091bb4bb4cb59b5bb5cb61d94da2da5daadacdad2644896c96ce6d2912b49b63b64d92d95da4 ++
      wordBlock 12 3 0x2744a991a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : TetraIrreducible2Modes.m599.check models[0]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 12 60 0x2744a991a0f615b1ad23642d67681bb1bcad3a45496897928d2a64ac9d12d6401b02d0362602764884ad6ca6d16d66f16f26f691091bb4bb4cb59b5bb5cb61d94da2da5daadacdad2644896c96ce6d2912b49b63b64d92d95da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : TetraIrreducible2Modes.m605.check models[0]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 12 60 0x6b288589aa59b03b0cc85ca2d2c26226327248c48e4ac6cc6ce6f26f4911915919b59b5ab62b63d91d95da9dac2862f45055a971184395aa8cc6267268e791a63accb19cacd15d622602744884a96d191091ab4cda2246485903 ++
      wordBlock 12 51 0xeb0f415a17519e1a93053063103863a03a244344546054554854c6626746866a978e7a27a98838868888c38d08d1a43a74ad1ae3af4b11b1ac8cca9d05d1ad4cd55d5a303334446469646651⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : TetraIrreducible2Modes.m609.check models[0]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span500 : TetraIrreducible2Modes.m500.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input0 (by decide +kernel) h0)

theorem span527 : TetraIrreducible2Modes.m527.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input1 (by decide +kernel) h1)

theorem span553 : TetraIrreducible2Modes.m553.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input2 (by decide +kernel) h2)

theorem span572 : TetraIrreducible2Modes.m572.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input3 (by decide +kernel) h3)

theorem span578 : TetraIrreducible2Modes.m578.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input4 (by decide +kernel) h4)

theorem span583 : TetraIrreducible2Modes.m583.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input5 (by decide +kernel) h5)

theorem span589 : TetraIrreducible2Modes.m589.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input6 (by decide +kernel) h6)

theorem span599 : TetraIrreducible2Modes.m599.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input7 (by decide +kernel) h7)

theorem span605 : TetraIrreducible2Modes.m605.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input8 (by decide +kernel) h8)

theorem span609 : TetraIrreducible2Modes.m609.Ranked models[0]! TetraPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=TetraPrefixes.p0) input9 (by decide +kernel) h9)


end Seven.GateBits.TetraIrreducible2Rows0
