module

public import Draft.Core.GateRowsData.ScalarOrbit3x1090oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1090oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1090quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1090quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1090twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1090twoRanges1

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1090

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible21ModesScalarFields1090.values beta1betaModesScalarFields1090.values a1 0 2003=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=979) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) one256 one384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) one768 one896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=467) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) one1024 one1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) one1280 one1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=211) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) one1536 one1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=83) one1792 one1920))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible21ModesScalarFields1090.values beta1betaModesScalarFields1090.values a2 0 2003=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=979) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) two256 two384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) two768 two896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=467) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) two1024 two1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) two1280 two1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=211) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) two1536 two1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=83) two1792 two1920))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible21ModesScalarFields1090.values beta1betaModesScalarFields1090.values a4 0 2003=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=979) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) quad256 quad384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) quad768 quad896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=467) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) quad1024 quad1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) quad1280 quad1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=211) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) quad1536 quad1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=83) quad1792 quad1920))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible21Modes.m1090.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1090 beta1betaModes.m1090.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible21Modes.m1090) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible21ModesScalarFields1090.values beta1betaModesScalarFields1090.values a1 a2 a4 BetaIrreducible21ModesScalarFields1090.physical beta1betaModesScalarFields1090.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1090
