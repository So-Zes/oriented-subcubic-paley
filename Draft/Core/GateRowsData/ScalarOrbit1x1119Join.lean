module

public import Draft.Core.GateRowsData.ScalarOrbit1x1119oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1119quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1119twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1119

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a1 0 930=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=418) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) one256 one384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=162) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=34) one768 one896)))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a2 0 930=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=418) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) two256 two384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=162) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=34) two768 two896)))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a4 0 930=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=418) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) quad256 quad384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=162) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=34) quad768 quad896)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.mark,.mark]=ids.toList)
    (complete : AlphaIrreducible12Modes.m1119.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1119 alpha1betaModes.m1119.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible12Modes.m1119) (ids:=ids) (pre:=[.tip,.mark,.mark])
    AlphaIrreducible12ModesScalarFields1119.values alpha1betaModesScalarFields1119.values a1 a2 a4 AlphaIrreducible12ModesScalarFields1119.physical alpha1betaModesScalarFields1119.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1119
