module

public import Draft.Core.GateRowsData.Suffix21112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible15Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible15Rows11

def input0 : Chunk := ⟨75,
      wordBlock 15 60 0xa5a34c42c796481d103a5334a8b08870bce651cd63a9977194346874d110a2575112a3a5502aa35711ae335c6cb99d735ae95e088c299858f140e2a9b4e96b2ad795b08b621b40f689ed2b6952d6b1ed65846b1a3640f254e903d235ad335acb0746152c6b1c233a8877458c0f1b1ed63 ++
      wordBlock 15 8 0x73058ac3158e318c6e6c9c1ad13d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible15Modes.m1581.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨76,
      wordBlock 15 60 0xa489a53185ab8447110e2a5d4cbb8ca23153caa95dc6cc11182d70a6615cc56b8c42d3a5acab5a36b8ad795b08b621b2236546d4c64c0c9d1942b4856910d2a5e303d957b59498293a58d1b2076443254e54cd10ba40f488691ad2b3aa2358d6b59d6c6c6b1ccabba2a0e9540ee305d10 ++
      wordBlock 15 8 0x70b18aa31ae6d186488ce95e543da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible15Modes.m1581.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21112.fits)
  all_goals decide +kernel

theorem span1581 : AlphaIrreducible15Modes.m1581.Ranked models[1]! AlphaPrefixes.p32 32 34 :=
  ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1))


end Seven.GateBits.AlphaIrreducible15Rows11
