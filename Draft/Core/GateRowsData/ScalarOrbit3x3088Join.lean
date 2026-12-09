module

public import Draft.Core.GateRowsData.ScalarOrbit3x3088oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3088quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3088twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x3088

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a1 0 730=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=346) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=218) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=90) one512 one640)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a2 0 730=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=346) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=218) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=90) two512 two640)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a4 0 730=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=346) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=218) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=90) quad512 quad640)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible20Modes.m3088.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 3088 beta1betaModes.m3088.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible20Modes.m3088) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible20ModesScalarFields3088.values beta1betaModesScalarFields3088.values a1 a2 a4 BetaIrreducible20ModesScalarFields3088.physical beta1betaModesScalarFields3088.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x3088
