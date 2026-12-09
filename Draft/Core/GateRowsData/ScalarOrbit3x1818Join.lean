module

public import Draft.Core.GateRowsData.ScalarOrbit3x1818oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1818quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1818twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1818

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields1818.values beta1betaModesScalarFields1818.values a1 0 612=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=356) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=228) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=100) one384 one512)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible3ModesScalarFields1818.values beta1betaModesScalarFields1818.values a2 0 612=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=356) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=228) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=100) two384 two512)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields1818.values beta1betaModesScalarFields1818.values a4 0 612=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=356) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=228) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=100) quad384 quad512)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible3Modes.m1818.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1818 beta1betaModes.m1818.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible3Modes.m1818) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible3ModesScalarFields1818.values beta1betaModesScalarFields1818.values a1 a2 a4 BetaIrreducible3ModesScalarFields1818.physical beta1betaModesScalarFields1818.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.run] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.run] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1818
