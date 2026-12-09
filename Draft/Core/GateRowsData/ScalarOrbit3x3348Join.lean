module

public import Draft.Core.GateRowsData.ScalarOrbit3x3348oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3348oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x3348quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3348quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x3348twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3348twoRanges1

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x3348

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible0ModesScalarFields3348.values beta1betaModesScalarFields3348.values a1 0 1438=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=670) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=286) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) one768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) one896 one1024)) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=158) one1152 (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=30) one1280 one1408))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible0ModesScalarFields3348.values beta1betaModesScalarFields3348.values a2 0 1438=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=670) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=286) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) two768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) two896 two1024)) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=158) two1152 (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=30) two1280 two1408))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible0ModesScalarFields3348.values beta1betaModesScalarFields3348.values a4 0 1438=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=670) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=286) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) quad768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) quad896 quad1024)) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=158) quad1152 (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=30) quad1280 quad1408))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible0Modes.m3348.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 3348 beta1betaModes.m3348.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible0Modes.m3348) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible0ModesScalarFields3348.values beta1betaModesScalarFields3348.values a1 a2 a4 BetaIrreducible0ModesScalarFields3348.physical beta1betaModesScalarFields3348.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x3348
