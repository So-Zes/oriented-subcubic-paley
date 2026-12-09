module

public import Draft.Core.GateRowsData.ScalarOrbit3x1146oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1146quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1146twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1146

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a1 0 690=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=306) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=178) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=50) one512 one640)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a2 0 690=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=306) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=178) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=50) two512 two640)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a4 0 690=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=306) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=178) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=50) quad512 quad640)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible9Modes.m1146.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1146 beta1betaModes.m1146.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible9Modes.m1146) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible9ModesScalarFields1146.values beta1betaModesScalarFields1146.values a1 a2 a4 BetaIrreducible9ModesScalarFields1146.physical beta1betaModesScalarFields1146.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1146
