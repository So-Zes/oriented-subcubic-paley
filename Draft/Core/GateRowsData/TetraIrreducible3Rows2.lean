module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.TetraIrreducible3Modes
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.TetraIrreducible3Rows2

def input0 : Chunk := ⟨21,
      wordBlock 12 60 0x6666a97118888a88ab8ca8f0958990a74a8cb11b13c62c8cc8dd1a28828c2c82ce3484d051051159059571a71e8608629609639a0aa9aabc74c753a05488d026026627027448848d4a84a96ca6ce91091391891ab61b63d94d95 ++
      wordBlock 12 54 0x67468d794795acaaceb1ab1eca9d13d61d6306608d1132d05a0761948b94cca65a65e6d06f0b29b2bb48b58cb4cb5da0da80750ab0ce11e1631952f031031e3603903943a84604704754c85585615a8662⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : TetraIrreducible3Modes.m688.check models[0]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨22,
      wordBlock 12 60 0x95895aad1ad4af4b11b13ba1c8dcd5d4ad4cd5a28828e2cc2ce34834c4d14d551051159161e75a9629639a2a29aa9aabba9c35cf4cf50f542954868e791accd6201e03548848d4a84a96ca6ce6d1910913918b4cb61b63d94da2 ++
      wordBlock 12 35 0x2263a2b181132a82d44f502969e6f58a3b2bd74da90ab21e2f43103183603944355585605615a96a97117a17a27a98888a88ab8ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : TetraIrreducible3Modes.m688.check models[0]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨24,
      wordBlock 12 60 0x74e7a282b8888a88ab958993a74b11b13ba3d1ad4c28834c34e51151559561a61e71a75e8639609639a29a3a2baa9aabbabc34c35c7415e1ab23454881aa63d1501e02b0352662744884a84a991091391891ab4cb61b63d95da2 ++
      wordBlock 12 29 0x835a54674ca8d63066115a34c1a20e308551a6bb58b5ed35d74dab14e1661953103184355585616666a9711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : TetraIrreducible3Modes.m688.check models[0]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span688 : TetraIrreducible3Modes.m688.Ranked models[0]! TetraPrefixes.p11 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=TetraPrefixes.p11) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=TetraPrefixes.p11) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=TetraPrefixes.p11) input2 (by decide +kernel) h2)))


end Seven.GateBits.TetraIrreducible3Rows2
