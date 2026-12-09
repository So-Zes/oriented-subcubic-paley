module

public import Draft.Core.GateRowsData.ScalarOrbit1x1101oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1101quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1101twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1101

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible12ModesScalarFields1101.values alpha1betaModesScalarFields1101.values a1 0 663=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=279) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) one0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) one128 one256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=151) one384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=23) one512 one640)))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1101.values alpha1betaModesScalarFields1101.values a2 0 663=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=279) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) two0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) two128 two256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=151) two384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=23) two512 two640)))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible12ModesScalarFields1101.values alpha1betaModesScalarFields1101.values a4 0 663=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=384) (m:=279) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=256) quad0 (ExceptionBlocks.window_join (start:=128) (n:=128) (m:=128) quad128 quad256)) (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=151) quad384 (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=23) quad512 quad640)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.mark,.run]=ids.toList)
    (complete : AlphaIrreducible12Modes.m1101.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1101 alpha1betaModes.m1101.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible12Modes.m1101) (ids:=ids) (pre:=[.tip,.mark,.run])
    AlphaIrreducible12ModesScalarFields1101.values alpha1betaModesScalarFields1101.values a1 a2 a4 AlphaIrreducible12ModesScalarFields1101.physical alpha1betaModesScalarFields1101.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.run,.mark,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.run,.mark,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1101
