module

public import Draft.Core.GateRowsData.ScalarOrbit3x3258oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3258oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x3258quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3258quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x3258twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3258twoRanges1

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x3258

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible4ModesScalarFields3258.values beta1betaModesScalarFields3258.values a1 0 1358=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=718) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=334) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) one640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) one768 one896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=206) one1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=78) one1152 one1280))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible4ModesScalarFields3258.values beta1betaModesScalarFields3258.values a2 0 1358=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=718) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=334) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) two640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) two768 two896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=206) two1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=78) two1152 two1280))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible4ModesScalarFields3258.values beta1betaModesScalarFields3258.values a4 0 1358=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=718) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512))) (ExceptionBlocks.window_join (start:=640) (n:=384) (m:=334) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=256) quad640 (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=128) quad768 quad896)) (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=206) quad1024 (ExceptionBlocks.window_join (start:=1152) (n:=128) (m:=78) quad1152 quad1280))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.run]=ids.toList)
    (complete : BetaIrreducible4Modes.m3258.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 3258 beta1betaModes.m3258.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible4Modes.m3258) (ids:=ids) (pre:=[.tip,.tip,.run])
    BetaIrreducible4ModesScalarFields3258.values beta1betaModesScalarFields3258.values a1 a2 a4 BetaIrreducible4ModesScalarFields3258.physical beta1betaModesScalarFields3258.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.run,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.run,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x3258
