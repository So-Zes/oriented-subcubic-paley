module

public import Draft.Core.GateRowsData.ScalarOrbit1x1811oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1811quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1811twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1811

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible17ModesScalarFields1811.values alpha1betaModesScalarFields1811.values a1 0 742=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=358) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=230) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=102) one512 one640)))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible17ModesScalarFields1811.values alpha1betaModesScalarFields1811.values a2 0 742=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=358) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=230) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=102) two512 two640)))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible17ModesScalarFields1811.values alpha1betaModesScalarFields1811.values a4 0 742=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=358) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=230) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=102) quad512 quad640)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.run]=ids.toList)
    (complete : AlphaIrreducible17Modes.m1811.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1811 alpha1betaModes.m1811.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible17Modes.m1811) (ids:=ids) (pre:=[.tip,.run])
    AlphaIrreducible17ModesScalarFields1811.values alpha1betaModesScalarFields1811.values a1 a2 a4 AlphaIrreducible17ModesScalarFields1811.physical alpha1betaModesScalarFields1811.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.run,.mark,.mark,.mark,.run] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.run,.mark,.mark,.mark,.run] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1811
