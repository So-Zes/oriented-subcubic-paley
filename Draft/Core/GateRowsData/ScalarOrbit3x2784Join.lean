module

public import Draft.Core.GateRowsData.ScalarOrbit3x2784oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2784quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2784twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x2784

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible7ModesScalarFields2784.values beta1betaModesScalarFields2784.values a1 0 800=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=416) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=160) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=32) one640 one768)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible7ModesScalarFields2784.values beta1betaModesScalarFields2784.values a2 0 800=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=416) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=160) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=32) two640 two768)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible7ModesScalarFields2784.values beta1betaModesScalarFields2784.values a4 0 800=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=416) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=160) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=32) quad640 quad768)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible7Modes.m2784.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 2784 beta1betaModes.m2784.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible7Modes.m2784) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible7ModesScalarFields2784.values beta1betaModesScalarFields2784.values a1 a2 a4 BetaIrreducible7ModesScalarFields2784.physical beta1betaModesScalarFields2784.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x2784
