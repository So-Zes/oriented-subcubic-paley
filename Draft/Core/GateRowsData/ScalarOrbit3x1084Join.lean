module

public import Draft.Core.GateRowsData.ScalarOrbit3x1084oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1084oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1084oneRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x1084oneRanges3
public import Draft.Core.GateRowsData.ScalarOrbit3x1084quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1084quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1084quadRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x1084quadRanges3
public import Draft.Core.GateRowsData.ScalarOrbit3x1084twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1084twoRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1084twoRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x1084twoRanges3

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1084

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 0 3105=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1536) (m:=1569) (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) one768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) one896 one1024)) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=256) one1152 (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) one1280 one1408)))) (ExceptionBlocks.window_join (start:=1536) (n:=768) (m:=801) (ExceptionBlocks.window_join (start:=1536) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) one1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) one1664 one1792)) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) one1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) one2048 one2176))) (ExceptionBlocks.window_join (start:=2304) (n:=384) (m:=417) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=256) one2304 (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) one2432 one2560)) (ExceptionBlocks.window_join (start:=2688) (n:=256) (m:=161) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) one2688 one2816) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=33) one2944 one3072)))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a2 0 3105=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1536) (m:=1569) (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) two768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) two896 two1024)) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=256) two1152 (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) two1280 two1408)))) (ExceptionBlocks.window_join (start:=1536) (n:=768) (m:=801) (ExceptionBlocks.window_join (start:=1536) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) two1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) two1664 two1792)) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) two1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) two2048 two2176))) (ExceptionBlocks.window_join (start:=2304) (n:=384) (m:=417) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=256) two2304 (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) two2432 two2560)) (ExceptionBlocks.window_join (start:=2688) (n:=256) (m:=161) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) two2688 two2816) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=33) two2944 two3072)))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a4 0 3105=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1536) (m:=1569) (ExceptionBlocks.window_join (start:=0) (n:=768) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=256) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640))) (ExceptionBlocks.window_join (start:=768) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=256) quad768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) quad896 quad1024)) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=256) quad1152 (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) quad1280 quad1408)))) (ExceptionBlocks.window_join (start:=1536) (n:=768) (m:=801) (ExceptionBlocks.window_join (start:=1536) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=256) quad1536 (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) quad1664 quad1792)) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) quad1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) quad2048 quad2176))) (ExceptionBlocks.window_join (start:=2304) (n:=384) (m:=417) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=256) quad2304 (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) quad2432 quad2560)) (ExceptionBlocks.window_join (start:=2688) (n:=256) (m:=161) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) quad2688 quad2816) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=33) quad2944 quad3072)))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible25Modes.m1084.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1084 beta1betaModes.m1084.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible25Modes.m1084) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible25ModesScalarFields1084.values beta1betaModesScalarFields1084.values a1 a2 a4 BetaIrreducible25ModesScalarFields1084.physical beta1betaModesScalarFields1084.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1084
