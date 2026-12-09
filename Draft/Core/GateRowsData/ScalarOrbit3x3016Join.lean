module

public import Draft.Core.GateRowsData.ScalarOrbit3x3016oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3016quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3016twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x3016

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible22ModesScalarFields3016.values beta1betaModesScalarFields3016.values a1 0 946=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=434) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) one256 one384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=178) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=50) one768 one896)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible22ModesScalarFields3016.values beta1betaModesScalarFields3016.values a2 0 946=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=434) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) two256 two384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=178) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=50) two768 two896)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible22ModesScalarFields3016.values beta1betaModesScalarFields3016.values a4 0 946=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=434) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) quad256 quad384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=178) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=50) quad768 quad896)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible22Modes.m3016.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 3016 beta1betaModes.m3016.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible22Modes.m3016) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible22ModesScalarFields3016.values beta1betaModesScalarFields3016.values a1 a2 a4 BetaIrreducible22ModesScalarFields3016.physical beta1betaModesScalarFields3016.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x3016
