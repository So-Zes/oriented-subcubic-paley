module

public import Draft.Core.GateRowsData.ScalarOrbit3x1108oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1108quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1108twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1108

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a1 0 585=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=329) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=201) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=73) one384 one512)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a2 0 585=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=329) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=201) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=73) two384 two512)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a4 0 585=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=329) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=201) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=73) quad384 quad512)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible19Modes.m1108.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1108 beta1betaModes.m1108.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible19Modes.m1108) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible19ModesScalarFields1108.values beta1betaModesScalarFields1108.values a1 a2 a4 BetaIrreducible19ModesScalarFields1108.physical beta1betaModesScalarFields1108.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1108
