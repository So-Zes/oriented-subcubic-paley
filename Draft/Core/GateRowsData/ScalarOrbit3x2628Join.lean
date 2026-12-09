module

public import Draft.Core.GateRowsData.ScalarOrbit3x2628oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2628oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x2628quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2628quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x2628twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2628twoRanges1

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x2628

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible3ModesScalarFields2628.values beta1betaModesScalarFields2628.values a1 0 1835=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=939) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) one640 one768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=427) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) one896 one1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) one1152 one1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=171) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) one1408 one1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=43) one1664 one1792))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible3ModesScalarFields2628.values beta1betaModesScalarFields2628.values a2 0 1835=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=939) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) two640 two768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=427) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) two896 two1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) two1152 two1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=171) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) two1408 two1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=43) two1664 two1792))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible3ModesScalarFields2628.values beta1betaModesScalarFields2628.values a4 0 1835=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=939) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) quad640 quad768))) (ExceptionBlocks.window_join (start:=896) (n:=512) (m:=427) (ExceptionBlocks.window_join (start:=896) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=128) quad896 quad1024) (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=128) quad1152 quad1280)) (ExceptionBlocks.window_join (start:=1408) (n:=256) (m:=171) (ExceptionBlocks.window_join (start:=1408) (n:=128) (m:=128) quad1408 quad1536) (ExceptionBlocks.window_join (start:=1664) (n:=128) (m:=43) quad1664 quad1792))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible3Modes.m2628.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 2628 beta1betaModes.m2628.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible3Modes.m2628) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible3ModesScalarFields2628.values beta1betaModesScalarFields2628.values a1 a2 a4 BetaIrreducible3ModesScalarFields2628.physical beta1betaModesScalarFields2628.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x2628
