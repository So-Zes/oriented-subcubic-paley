module

public import Draft.Core.GateRowsData.ScalarOrbit3x3322oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3322quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3322twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x3322

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible17ModesScalarFields3322.values beta1betaModesScalarFields3322.values a1 0 820=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=436) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=180) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=52) one640 one768)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible17ModesScalarFields3322.values beta1betaModesScalarFields3322.values a2 0 820=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=436) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=180) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=52) two640 two768)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible17ModesScalarFields3322.values beta1betaModesScalarFields3322.values a4 0 820=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=436) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=180) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=52) quad640 quad768)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible17Modes.m3322.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 3322 beta1betaModes.m3322.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible17Modes.m3322) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible17ModesScalarFields3322.values beta1betaModesScalarFields3322.values a1 a2 a4 BetaIrreducible17ModesScalarFields3322.physical beta1betaModesScalarFields3322.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x3322
