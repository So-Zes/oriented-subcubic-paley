module

public import Draft.Core.GateRowsData.ScalarOrbit3x1308oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1308quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1308twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1308

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a1 0 698=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=314) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=186) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=58) one512 one640)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a2 0 698=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=314) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=186) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=58) two512 two640)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a4 0 698=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=314) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=186) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=58) quad512 quad640)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible9Modes.m1308.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1308 beta1betaModes.m1308.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible9Modes.m1308) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible9ModesScalarFields1308.values beta1betaModesScalarFields1308.values a1 a2 a4 BetaIrreducible9ModesScalarFields1308.physical beta1betaModesScalarFields1308.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1308
