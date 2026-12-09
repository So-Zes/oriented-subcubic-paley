module

public import Draft.Core.GateRowsData.ScalarOrbit3x1066oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1066oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1066oneRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x1066quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1066quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1066quadRanges2
public import Draft.Core.GateRowsData.ScalarOrbit3x1066twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1066twoRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1066twoRanges2

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1066

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible27ModesScalarFields1066.values beta1betaModesScalarFields1066.values a1 0 2125=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=1101) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) one256 one384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) one768 one896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=589) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) one1024 one1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) one1280 one1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=333) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) one1536 one1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=205) one1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=77) one1920 one2048)))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible27ModesScalarFields1066.values beta1betaModesScalarFields1066.values a2 0 2125=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=1101) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) two256 two384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) two768 two896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=589) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) two1024 two1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) two1280 two1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=333) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) two1536 two1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=205) two1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=77) two1920 two2048)))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible27ModesScalarFields1066.values beta1betaModesScalarFields1066.values a4 0 2125=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=1101) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) quad256 quad384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) quad768 quad896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=589) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) quad1024 quad1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) quad1280 quad1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=333) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) quad1536 quad1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=205) quad1792 (ExceptionBlocks.window_join (start:=1920) (n:=128) (m:=77) quad1920 quad2048)))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible27Modes.m1066.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1066 beta1betaModes.m1066.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible27Modes.m1066) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible27ModesScalarFields1066.values beta1betaModesScalarFields1066.values a1 a2 a4 BetaIrreducible27ModesScalarFields1066.physical beta1betaModesScalarFields1066.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1066
