module

public import Draft.Core.GateRowsData.ScalarOrbit3x2566oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2566quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x2566twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x2566

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a1 0 604=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=348) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=220) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=92) one384 one512)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a2 0 604=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=348) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=220) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=92) two384 two512)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a4 0 604=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=348) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=220) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=92) quad384 quad512)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible19Modes.m2566.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 2566 beta1betaModes.m2566.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible19Modes.m2566) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible19ModesScalarFields2566.values beta1betaModesScalarFields2566.values a1 a2 a4 BetaIrreducible19ModesScalarFields2566.physical beta1betaModesScalarFields2566.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x2566
