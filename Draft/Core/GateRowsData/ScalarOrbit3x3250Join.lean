module

public import Draft.Core.GateRowsData.ScalarOrbit3x3250oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3250oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x3250oneRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x3250oneRanges3
public import Draft.Core.GateRowsData.ScalarOrbit3x3250quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3250quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x3250quadRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x3250quadRanges3
public import Draft.Core.GateRowsData.ScalarOrbit3x3250twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3250twoRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x3250twoRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x3250twoRanges3

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x3250

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a1 0 3754=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1920) (m:=1834) (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) one640 one768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) one896 one1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) one1152 one1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) one1408 one1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) one1664 one1792)))) (ExceptionBlocks.window_join (start:=1920) (n:=896) (m:=938) (ExceptionBlocks.window_join (start:=1920) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) one1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) one2048 one2176)) (ExceptionBlocks.window_join (start:=2304) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) one2304 one2432) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) one2560 one2688))) (ExceptionBlocks.window_join (start:=2816) (n:=512) (m:=426) (ExceptionBlocks.window_join (start:=2816) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) one2816 one2944) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) one3072 one3200)) (ExceptionBlocks.window_join (start:=3328) (n:=256) (m:=170) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) one3328 one3456) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=42) one3584 one3712)))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a2 0 3754=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1920) (m:=1834) (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) two640 two768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) two896 two1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) two1152 two1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) two1408 two1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) two1664 two1792)))) (ExceptionBlocks.window_join (start:=1920) (n:=896) (m:=938) (ExceptionBlocks.window_join (start:=1920) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) two1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) two2048 two2176)) (ExceptionBlocks.window_join (start:=2304) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) two2304 two2432) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) two2560 two2688))) (ExceptionBlocks.window_join (start:=2816) (n:=512) (m:=426) (ExceptionBlocks.window_join (start:=2816) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) two2816 two2944) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) two3072 two3200)) (ExceptionBlocks.window_join (start:=3328) (n:=256) (m:=170) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) two3328 two3456) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=42) two3584 two3712)))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a4 0 3754=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1920) (m:=1834) (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=1024) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) quad640 quad768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) quad896 quad1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) quad1152 quad1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) quad1408 quad1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=128) quad1664 quad1792)))) (ExceptionBlocks.window_join (start:=1920) (n:=896) (m:=938) (ExceptionBlocks.window_join (start:=1920) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=256) quad1920 (ExceptionBlocks.window_join (start:=2048) (n:=128) (m:=128) quad2048 quad2176)) (ExceptionBlocks.window_join (start:=2304) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2304) (n:=128) (m:=128) quad2304 quad2432) (ExceptionBlocks.window_join (start:=2560) (n:=128) (m:=128) quad2560 quad2688))) (ExceptionBlocks.window_join (start:=2816) (n:=512) (m:=426) (ExceptionBlocks.window_join (start:=2816) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=2816) (n:=128) (m:=128) quad2816 quad2944) (ExceptionBlocks.window_join (start:=3072) (n:=128) (m:=128) quad3072 quad3200)) (ExceptionBlocks.window_join (start:=3328) (n:=256) (m:=170) (ExceptionBlocks.window_join (start:=3328) (n:=128) (m:=128) quad3328 quad3456) (ExceptionBlocks.window_join (start:=3584) (n:=128) (m:=42) quad3584 quad3712)))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible20Modes.m3250.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 3250 beta1betaModes.m3250.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible20Modes.m3250) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible20ModesScalarFields3250.values beta1betaModesScalarFields3250.values a1 a2 a4 BetaIrreducible20ModesScalarFields3250.physical beta1betaModesScalarFields3250.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x3250
