module

public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible7Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible7Rows31

def input0 : Chunk := ⟨348,
      wordBlock 18 60 0x2de94e4884d8d5694b5b0af3260cc9935076d49c360a92d8d8d48135b44e54c39a34e7954d9d937494f6a956f15656d5d945b0b56d4c5b5733689d43c75113d45675364d5a0760add8913635cd8d90e41e390b8e4ce39b39581d56655664659b3b3163d48d766ce2d400b5ac35400e5004f0b53c605a06f3280cca175300d8468d7954f58f5285 ++
      wordBlock 18 6 0x2dbc56daad4d70b4802d214b635⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible7Modes.m1164.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨349,
      wordBlock 18 60 0x2d204b4a92dc08b7a235204da3336c6ce48539234eb4c3ae9136364d9d937614e40957495a40b3266cdc4b5113d4567515bd45735274d4d935689d5b4760add8533631ad9c48bb0335214e42e39b38eace59b3b66ce2d0b4bba435c40d7923ac6d3840559c15840561196840cca035280d846f6159d8a036303d9a24b42ecc2a4d7955a11b3363 ++
      wordBlock 18 10 0xd4c6137a22d214b6353687936354d9c158d6cc9835246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible7Modes.m1164.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span1164 : BetaIrreducible7Modes.m1164.Ranked models[3]! BetaPrefixes.p331 134 136 :=
  ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1))


end Seven.GateBits.BetaIrreducible7Rows31
