module

public import Draft.Core.GateRowsData.ScalarOrbit1x1091oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1091oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit1x1091quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1091quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit1x1091twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1091twoRanges1

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1091

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible11ModesScalarFields1091.values alpha1betaModesScalarFields1091.values a1 0 1927=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=903) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) one256 one384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) one768 one896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=391) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) one1024 one1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) one1280 one1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=135) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) one1536 one1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=7) one1792 one1920))))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible11ModesScalarFields1091.values alpha1betaModesScalarFields1091.values a2 0 1927=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=903) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) two256 two384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) two768 two896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=391) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) two1024 two1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) two1280 two1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=135) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) two1536 two1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=7) two1792 two1920))))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible11ModesScalarFields1091.values alpha1betaModesScalarFields1091.values a4 0 1927=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=1024) (m:=903) (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) quad256 quad384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) quad768 quad896))) (ExceptionBlocks.window_join (start:=1024) (n:=512) (m:=391) (ExceptionBlocks.window_join (start:=1024) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) quad1024 quad1152) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) quad1280 quad1408)) (ExceptionBlocks.window_join (start:=1536) (n:=256) (m:=135) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=128) quad1536 quad1664) (ExceptionBlocks.window_join (start:=1792) (n:=128) (m:=7) quad1792 quad1920))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.run]=ids.toList)
    (complete : AlphaIrreducible11Modes.m1091.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1091 alpha1betaModes.m1091.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible11Modes.m1091) (ids:=ids) (pre:=[.tip,.run])
    AlphaIrreducible11ModesScalarFields1091.values alpha1betaModesScalarFields1091.values a1 a2 a4 AlphaIrreducible11ModesScalarFields1091.physical alpha1betaModesScalarFields1091.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.run,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.run,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1091
