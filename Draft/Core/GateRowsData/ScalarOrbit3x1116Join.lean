module

public import Draft.Core.GateRowsData.ScalarOrbit3x1116oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1116oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1116quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1116quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1116twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1116twoRanges1

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1116

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible4ModesScalarFields1116.values beta1betaModesScalarFields1116.values a1 0 1192=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=552) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512))) (ExceptionBlocks.window_join (start:=640) (n:=256) (m:=296) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) one640 one768) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=168) one896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=40) one1024 one1152))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible4ModesScalarFields1116.values beta1betaModesScalarFields1116.values a2 0 1192=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=552) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512))) (ExceptionBlocks.window_join (start:=640) (n:=256) (m:=296) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) two640 two768) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=168) two896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=40) two1024 two1152))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible4ModesScalarFields1116.values beta1betaModesScalarFields1116.values a4 0 1192=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=640) (m:=552) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=384) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=256) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512))) (ExceptionBlocks.window_join (start:=640) (n:=256) (m:=296) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) quad640 quad768) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=168) quad896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=40) quad1024 quad1152))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible4Modes.m1116.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1116 beta1betaModes.m1116.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible4Modes.m1116) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible4ModesScalarFields1116.values beta1betaModesScalarFields1116.values a1 a2 a4 BetaIrreducible4ModesScalarFields1116.physical beta1betaModesScalarFields1116.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1116
