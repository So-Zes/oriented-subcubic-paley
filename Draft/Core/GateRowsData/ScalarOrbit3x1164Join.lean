module

public import Draft.Core.GateRowsData.ScalarOrbit3x1164oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1164quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1164twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1164

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible7ModesScalarFields1164.values beta1betaModesScalarFields1164.values a1 0 1003=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=491) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) one256 one384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=235) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=107) one768 one896)))

private theorem two : ExceptionBlocks.window twice BetaIrreducible7ModesScalarFields1164.values beta1betaModesScalarFields1164.values a2 0 1003=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=491) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) two256 two384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=235) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=107) two768 two896)))

private theorem quad : ExceptionBlocks.window four BetaIrreducible7ModesScalarFields1164.values beta1betaModesScalarFields1164.values a4 0 1003=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=491) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) quad256 quad384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=235) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=107) quad768 quad896)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible7Modes.m1164.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1164 beta1betaModes.m1164.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible7Modes.m1164) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible7ModesScalarFields1164.values beta1betaModesScalarFields1164.values a1 a2 a4 BetaIrreducible7ModesScalarFields1164.physical beta1betaModesScalarFields1164.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.run,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1164
