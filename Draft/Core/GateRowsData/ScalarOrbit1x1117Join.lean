module

public import Draft.Core.GateRowsData.ScalarOrbit1x1117oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1117quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit1x1117twoRanges0

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit1x1117

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id AlphaIrreducible12ModesScalarFields1117.values alpha1betaModesScalarFields1117.values a1 0 573=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=317) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=189) one256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=61) one384 one512)))

private theorem two : ExceptionBlocks.window twice AlphaIrreducible12ModesScalarFields1117.values alpha1betaModesScalarFields1117.values a2 0 573=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=317) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=189) two256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=61) two384 two512)))

private theorem quad : ExceptionBlocks.window four AlphaIrreducible12ModesScalarFields1117.values alpha1betaModesScalarFields1117.values a4 0 573=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=317) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=189) quad256 (ExceptionBlocks.window_join (start:=384) (n:=128) (m:=61) quad384 quad512)))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.mark,.mark]=ids.toList)
    (complete : AlphaIrreducible12Modes.m1117.Ranked GateBits.models[1]! ids 0 ids.size) : Scalars.Receipt GateBits.models[1]! 1117 alpha1betaModes.m1117.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[1]!) (r:=AlphaIrreducible12Modes.m1117) (ids:=ids) (pre:=[.tip,.mark,.mark])
    AlphaIrreducible12ModesScalarFields1117.values alpha1betaModesScalarFields1117.values a1 a2 a4 AlphaIrreducible12ModesScalarFields1117.physical alpha1betaModesScalarFields1117.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.mark,.mark,.run,.mark,.mark,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit1x1117
