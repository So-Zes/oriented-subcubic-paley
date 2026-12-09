module

public import Draft.Core.GateRowsData.ScalarOrbit1x1069oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1069quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1069twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1069

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1069.values alpha1betaModesScalarFields1069.values a1 0 501=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=245) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=117) one256 one384))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1069.values alpha1betaModesScalarFields1069.values a2 0 501=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=245) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=117) two256 two384))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible11ModesScalarFields1069.values alpha1betaModesScalarFields1069.values a4 0 501=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=245) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=117) quad256 quad384))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.mark,.run]=ids.toList)
    (complete : AlphaIrreducible11Modes.m1069.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1069 alpha1betaModes.m1069.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible11Modes.m1069) (ids:=ids) (pre:=[.tip,.mark,.run])
    AlphaIrreducible11ModesScalarFields1069.values alpha1betaModesScalarFields1069.values a1 a2 a4 AlphaIrreducible11ModesScalarFields1069.physical alpha1betaModesScalarFields1069.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.run,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.run,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1069
