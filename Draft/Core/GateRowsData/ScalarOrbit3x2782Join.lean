module

public import Draft.Core.GateRowsData.ScalarOrbit3x2782oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2782quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2782twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x2782

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a1 0 725=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=341) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=213) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=85) one512 one640)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a2 0 725=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=341) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=213) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=85) two512 two640)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a4 0 725=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=341) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=213) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=85) quad512 quad640)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible18Modes.m2782.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 2782 beta1betaModes.m2782.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible18Modes.m2782) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible18ModesScalarFields2782.values beta1betaModesScalarFields2782.values a1 a2 a4 BetaIrreducible18ModesScalarFields2782.physical beta1betaModesScalarFields2782.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x2782
