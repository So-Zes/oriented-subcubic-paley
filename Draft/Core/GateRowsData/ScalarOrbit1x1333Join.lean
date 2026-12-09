module

public import Draft.Core.GateRowsData.ScalarOrbit1x1333oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1333oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit1x1333oneRanges2
public import Draft.Core.GateRowsData.ScalarOrbit1x1333oneRanges3
public import Draft.Core.GateRowsData.ScalarOrbit1x1333quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1333quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit1x1333quadRanges2
public import Draft.Core.GateRowsData.ScalarOrbit1x1333quadRanges3
public import Draft.Core.GateRowsData.ScalarOrbit1x1333twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1333twoRanges1
public import Draft.Core.GateRowsData.ScalarOrbit1x1333twoRanges2
public import Draft.Core.GateRowsData.ScalarOrbit1x1333twoRanges3

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1333

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 0 3880=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1920) (m:=1960) (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) one640 one768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) one896 one1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) one1152 one1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) one1408 one1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) one1664 one1792)))) (ExceptionBlocks.window_join (start:=1920) (n:=1024) (m:=936) (ExceptionBlocks.window_join (start:=1920) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=1920) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) one1920 one2048) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) one2176 one2304)) (ExceptionBlocks.window_join (start:=2432) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) one2432 one2560) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) one2688 one2816))) (ExceptionBlocks.window_join (start:=2944) (n:=512) (m:=424) (ExceptionBlocks.window_join (start:=2944) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=128) one2944 one3072) (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=128) one3200 one3328)) (ExceptionBlocks.window_join (start:=3456) (n:=256) (m:=168) (ExceptionBlocks.window_join (start:=3456) (n:=128) (m:=128) one3456 one3584) (ExceptionBlocks.window_join (start:=3712) (n:=128) (m:=40) one3712 one3840)))))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a2 0 3880=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1920) (m:=1960) (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) two640 two768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) two896 two1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) two1152 two1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) two1408 two1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) two1664 two1792)))) (ExceptionBlocks.window_join (start:=1920) (n:=1024) (m:=936) (ExceptionBlocks.window_join (start:=1920) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=1920) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) two1920 two2048) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) two2176 two2304)) (ExceptionBlocks.window_join (start:=2432) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) two2432 two2560) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) two2688 two2816))) (ExceptionBlocks.window_join (start:=2944) (n:=512) (m:=424) (ExceptionBlocks.window_join (start:=2944) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=128) two2944 two3072) (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=128) two3200 two3328)) (ExceptionBlocks.window_join (start:=3456) (n:=256) (m:=168) (ExceptionBlocks.window_join (start:=3456) (n:=128) (m:=128) two3456 two3584) (ExceptionBlocks.window_join (start:=3712) (n:=128) (m:=40) two3712 two3840)))))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a4 0 3880=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1920) (m:=1960) (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) quad640 quad768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) quad896 quad1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) quad1152 quad1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) quad1408 quad1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) quad1664 quad1792)))) (ExceptionBlocks.window_join (start:=1920) (n:=1024) (m:=936) (ExceptionBlocks.window_join (start:=1920) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=1920) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=128) quad1920 quad2048) (ExceptionBlocks.window_join (start:=2176) (n:=128) (m:=128) quad2176 quad2304)) (ExceptionBlocks.window_join (start:=2432) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2432) (n:=128) (m:=128) quad2432 quad2560) (ExceptionBlocks.window_join (start:=2688) (n:=128) (m:=128) quad2688 quad2816))) (ExceptionBlocks.window_join (start:=2944) (n:=512) (m:=424) (ExceptionBlocks.window_join (start:=2944) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2944) (n:=128) (m:=128) quad2944 quad3072) (ExceptionBlocks.window_join (start:=3200) (n:=128) (m:=128) quad3200 quad3328)) (ExceptionBlocks.window_join (start:=3456) (n:=256) (m:=168) (ExceptionBlocks.window_join (start:=3456) (n:=128) (m:=128) quad3456 quad3584) (ExceptionBlocks.window_join (start:=3712) (n:=128) (m:=40) quad3712 quad3840)))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.mark,.mark]=ids.toList)
    (complete : AlphaIrreducible14Modes.m1333.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1333 alpha1betaModes.m1333.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible14Modes.m1333) (ids:=ids) (pre:=[.tip,.mark,.mark])
    AlphaIrreducible14ModesScalarFields1333.values alpha1betaModesScalarFields1333.values a1 a2 a4 AlphaIrreducible14ModesScalarFields1333.physical alpha1betaModesScalarFields1333.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1333
