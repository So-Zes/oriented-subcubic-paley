module

public import Draft.Core.GateRowsData.ScalarOrbit1x1085oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1085quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1085twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1085

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a1 0 643=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=259) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=131) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=3) one512 one640)))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a2 0 643=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=259) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=131) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=3) two512 two640)))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a4 0 643=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=259) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=131) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=3) quad512 quad640)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.run]=ids.toList)
    (complete : AlphaIrreducible11Modes.m1085.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1085 alpha1betaModes.m1085.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible11Modes.m1085) (ids:=ids) (pre:=[.tip,.run])
    AlphaIrreducible11ModesScalarFields1085.values alpha1betaModesScalarFields1085.values a1 a2 a4 AlphaIrreducible11ModesScalarFields1085.physical alpha1betaModesScalarFields1085.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.run,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.run,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1085
