module

public import Draft.Core.GateRowsData.ScalarOrbit3x1092oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1092oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1092oneRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x1092quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1092quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1092quadRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x1092twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1092twoRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1092twoRanges2

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1092

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible10ModesScalarFields1092.values beta1betaModesScalarFields1092.values a1 0 2823=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1408) (m:=1415) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) one640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) one768 one896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=256) one1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) one1152 one1280)))) (ExceptionBlocks.window_join (start:=1408) (n:=768) (m:=647) (ExceptionBlocks.window_join (start:=1408) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=256) one1408 (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) one1536 one1664)) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=256) one1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) one1920 one2048))) (ExceptionBlocks.window_join (start:=2176) (n:=384) (m:=263) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=256) one2176 (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) one2304 one2432)) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=135) one2560 (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=7) one2688 one2816)))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible10ModesScalarFields1092.values beta1betaModesScalarFields1092.values a2 0 2823=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1408) (m:=1415) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) two640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) two768 two896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=256) two1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) two1152 two1280)))) (ExceptionBlocks.window_join (start:=1408) (n:=768) (m:=647) (ExceptionBlocks.window_join (start:=1408) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=256) two1408 (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) two1536 two1664)) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=256) two1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) two1920 two2048))) (ExceptionBlocks.window_join (start:=2176) (n:=384) (m:=263) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=256) two2176 (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) two2304 two2432)) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=135) two2560 (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=7) two2688 two2816)))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible10ModesScalarFields1092.values beta1betaModesScalarFields1092.values a4 0 2823=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1408) (m:=1415) (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=768) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) quad640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) quad768 quad896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=256) quad1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) quad1152 quad1280)))) (ExceptionBlocks.window_join (start:=1408) (n:=768) (m:=647) (ExceptionBlocks.window_join (start:=1408) (n:=384) (m:=384) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=256) quad1408 (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) quad1536 quad1664)) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=256) quad1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) quad1920 quad2048))) (ExceptionBlocks.window_join (start:=2176) (n:=384) (m:=263) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=256) quad2176 (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) quad2304 quad2432)) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=135) quad2560 (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=7) quad2688 quad2816)))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible10Modes.m1092.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1092 beta1betaModes.m1092.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible10Modes.m1092) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible10ModesScalarFields1092.values beta1betaModesScalarFields1092.values a1 a2 a4 BetaIrreducible10ModesScalarFields1092.physical beta1betaModesScalarFields1092.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1092
