module

public import Draft.Core.GateRowsData.ScalarOrbit3x1810oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1810quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1810twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1810

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a1 0 597=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=341) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=213) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=85) one384 one512)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a2 0 597=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=341) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=213) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=85) two384 two512)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a4 0 597=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=341) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=213) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=85) quad384 quad512)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible18Modes.m1810.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1810 beta1betaModes.m1810.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible18Modes.m1810) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible18ModesScalarFields1810.values beta1betaModesScalarFields1810.values a1 a2 a4 BetaIrreducible18ModesScalarFields1810.physical beta1betaModesScalarFields1810.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.run] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.mark,.run] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1810
