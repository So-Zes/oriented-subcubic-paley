module

public import Draft.Core.GateRowsData.ScalarOrbit3x1324oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1324quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1324twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1324

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields1324.values beta1betaModesScalarFields1324.values a1 0 825=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=441) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=185) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=57) one640 one768)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields1324.values beta1betaModesScalarFields1324.values a2 0 825=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=441) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=185) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=57) two640 two768)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible18ModesScalarFields1324.values beta1betaModesScalarFields1324.values a4 0 825=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=441) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=185) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=57) quad640 quad768)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible18Modes.m1324.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1324 beta1betaModes.m1324.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible18Modes.m1324) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible18ModesScalarFields1324.values beta1betaModesScalarFields1324.values a1 a2 a4 BetaIrreducible18ModesScalarFields1324.physical beta1betaModesScalarFields1324.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1324
