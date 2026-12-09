module

public import Draft.Core.GateRowsData.ScalarOrbit3x3090oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3090quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x3090twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x3090

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a1 0 593=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=337) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=209) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=81) one384 one512)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a2 0 593=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=337) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=209) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=81) two384 two512)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a4 0 593=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=337) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=209) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=81) quad384 quad512)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible9Modes.m3090.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 3090 beta1betaModes.m3090.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible9Modes.m3090) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible9ModesScalarFields3090.values beta1betaModesScalarFields3090.values a1 a2 a4 BetaIrreducible9ModesScalarFields3090.physical beta1betaModesScalarFields3090.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x3090
