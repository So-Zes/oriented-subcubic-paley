module

public import Draft.Core.GateRowsData.ScalarOrbit3x1326oneRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1326oneRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1326quadRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1326quadRanges1
public import Draft.Core.GateRowsData.ScalarOrbit3x1326twoRanges0
public import Draft.Core.GateRowsData.ScalarOrbit3x1326twoRanges1

@[expose] public section

/-! # Reading every original scalar exception on the physical mode -/

namespace Seven.GateSheet.ScalarOrbit3x1326

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem one : ExceptionBlocks.window id BetaIrreducible7ModesScalarFields1326.values beta1betaModesScalarFields1326.values a1 0 1043=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=531) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) one0 one128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) one256 one384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=275) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) one512 one640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=147) one768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=19) one896 one1024))))

private theorem two : ExceptionBlocks.window twice BetaIrreducible7ModesScalarFields1326.values beta1betaModesScalarFields1326.values a2 0 1043=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=531) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) two0 two128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) two256 two384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=275) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) two512 two640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=147) two768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=19) two896 two1024))))

private theorem quad : ExceptionBlocks.window four BetaIrreducible7ModesScalarFields1326.values beta1betaModesScalarFields1326.values a4 0 1043=true :=
  (ExceptionBlocks.window_join (start:=0) (n:=512) (m:=531) (ExceptionBlocks.window_join (start:=0) (n:=256) (m:=256) (ExceptionBlocks.window_join (start:=0) (n:=128) (m:=128) quad0 quad128) (ExceptionBlocks.window_join (start:=256) (n:=128) (m:=128) quad256 quad384)) (ExceptionBlocks.window_join (start:=512) (n:=256) (m:=275) (ExceptionBlocks.window_join (start:=512) (n:=128) (m:=128) quad512 quad640) (ExceptionBlocks.window_join (start:=768) (n:=128) (m:=147) quad768 (ExceptionBlocks.window_join (start:=896) (n:=128) (m:=19) quad896 quad1024))))

theorem receipt {ids : Array Nat} (reps : Scalars.representatives [.tip,.tip,.mark]=ids.toList)
    (complete : BetaIrreducible7Modes.m1326.Ranked GateBits.models[3]! ids 0 ids.size) : Scalars.Receipt GateBits.models[3]! 1326 beta1betaModes.m1326.bad := by
  apply Scalars.receipt_of_windows (m:=GateBits.models[3]!) (r:=BetaIrreducible7Modes.m1326) (ids:=ids) (pre:=[.tip,.tip,.mark])
    BetaIrreducible7ModesScalarFields1326.values beta1betaModesScalarFields1326.values a1 a2 a4 BetaIrreducible7ModesScalarFields1326.physical beta1betaModesScalarFields1326.physical (by decide +kernel) (by decide +kernel) reps complete
  · exact one
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact two
  · rw [kinds,←show twice=Scalars.doubleCode [.tip,.tip,.mark,.mark,.mark,.run,.mark] from funext actual]
    exact quad

end Seven.GateSheet.ScalarOrbit3x1326
