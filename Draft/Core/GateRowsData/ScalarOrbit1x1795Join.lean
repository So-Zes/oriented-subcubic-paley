module

public import Draft.Core.GateRowsData.ScalarOrbit1x1795oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1795quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1795twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1795

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 0 805=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=421) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=165) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=37) one640 one768)))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a2 0 805=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=421) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=165) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=37) two640 two768)))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a4 0 805=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=421) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=165) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=37) quad640 quad768)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.mark,.mark]=ids.toList)
    (complete : AlphaIrreducible17Modes.m1795.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1795 alpha1betaModes.m1795.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible17Modes.m1795) (ids:=ids) (pre:=[.tip,.mark,.mark])
    AlphaIrreducible17ModesScalarFields1795.values alpha1betaModesScalarFields1795.values a1 a2 a4 AlphaIrreducible17ModesScalarFields1795.physical alpha1betaModesScalarFields1795.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.mark,.mark,.mark,.mark,.run] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.mark,.mark,.mark,.mark,.run] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1795
