module

public import Draft.Core.GateRowsData.ScalarOrbit3x2542oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2542oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x2542quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2542quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x2542twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2542twoRanges1

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x2542

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible25ModesScalarFields2542.values beta1betaModesScalarFields2542.values a1 0 1789=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=893) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) one384 one512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) one640 one768))) (ExceptionBlocks.window_join (start:=896) (n:=384) (m:=509) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) one896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) one1024 one1152)) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=253) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) one1280 one1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=125) one1536 one1664))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible25ModesScalarFields2542.values beta1betaModesScalarFields2542.values a2 0 1789=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=893) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) two384 two512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) two640 two768))) (ExceptionBlocks.window_join (start:=896) (n:=384) (m:=509) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) two896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) two1024 two1152)) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=253) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) two1280 two1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=125) two1536 two1664))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible25ModesScalarFields2542.values beta1betaModesScalarFields2542.values a4 0 1789=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=896) (m:=893) (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=512) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=128) quad384 quad512) (ExceptionBlocks.window_join (start:=640) (n:=128) (m:=128) quad640 quad768))) (ExceptionBlocks.window_join (start:=896) (n:=384) (m:=509) (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=256) quad896 (ExceptionBlocks.window_join (start:=1024) (n:=128) (m:=128) quad1024 quad1152)) (ExceptionBlocks.window_join (start:=1280) (n:=256) (m:=253) (ExceptionBlocks.window_join (start:=1280) (n:=128) (m:=128) quad1280 quad1408) (ExceptionBlocks.window_join (start:=1536) (n:=128) (m:=125) quad1536 quad1664))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible25Modes.m2542.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 2542 beta1betaModes.m2542.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible25Modes.m2542) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible25ModesScalarFields2542.values beta1betaModesScalarFields2542.values a1 a2 a4 BetaIrreducible25ModesScalarFields2542.physical beta1betaModesScalarFields2542.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x2542
