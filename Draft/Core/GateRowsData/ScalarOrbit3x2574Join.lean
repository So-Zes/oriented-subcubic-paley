module

public import Draft.Core.GateRowsData.ScalarOrbit3x2574oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2574quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2574twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x2574

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible4ModesScalarFields2574.values beta1betaModesScalarFields2574.values a1 0 873=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=489) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=233) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=105) one640 one768)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible4ModesScalarFields2574.values beta1betaModesScalarFields2574.values a2 0 873=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=489) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=233) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=105) two640 two768)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible4ModesScalarFields2574.values beta1betaModesScalarFields2574.values a4 0 873=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=489) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=233) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=105) quad640 quad768)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible4Modes.m2574.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 2574 beta1betaModes.m2574.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible4Modes.m2574) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible4ModesScalarFields2574.values beta1betaModesScalarFields2574.values a1 a2 a4 BetaIrreducible4ModesScalarFields2574.physical beta1betaModesScalarFields2574.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x2574
