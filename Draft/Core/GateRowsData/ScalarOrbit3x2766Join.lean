module

public import Draft.Core.GateRowsData.ScalarOrbit3x2766oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2766quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2766twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x2766

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a1 0 505=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=249) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=121) one256 one384))

private theorem two : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a2 0 505=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=249) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=121) two256 two384))

private theorem quad : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a4 0 505=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=249) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=121) quad256 quad384))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible9Modes.m2766.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 2766 beta1betaModes.m2766.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible9Modes.m2766) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible9ModesScalarFields2766.values beta1betaModesScalarFields2766.values a1 a2 a4 BetaIrreducible9ModesScalarFields2766.physical beta1betaModesScalarFields2766.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x2766
