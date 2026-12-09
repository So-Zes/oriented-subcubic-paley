module

public import Draft.Core.GateRowsData.ScalarOrbit1x1067oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1067quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1067twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1067

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1067.values alpha1betaModesScalarFields1067.values a1 0 507=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=251) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=123) one256 one384))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1067.values alpha1betaModesScalarFields1067.values a2 0 507=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=251) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=123) two256 two384))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible11ModesScalarFields1067.values alpha1betaModesScalarFields1067.values a4 0 507=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=251) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=123) quad256 quad384))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.run]=ids.toList)
    (complete : AlphaIrreducible11Modes.m1067.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1067 alpha1betaModes.m1067.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible11Modes.m1067) (ids:=ids) (pre:=[.tip,.run])
    AlphaIrreducible11ModesScalarFields1067.values alpha1betaModesScalarFields1067.values a1 a2 a4 AlphaIrreducible11ModesScalarFields1067.physical alpha1betaModesScalarFields1067.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.run,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.run,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1067
