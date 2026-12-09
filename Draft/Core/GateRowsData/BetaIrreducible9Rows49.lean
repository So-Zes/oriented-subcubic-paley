module

public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows49

def input0 : Chunk := ⟨344,
      wordBlock 18 60 0x2d200e4804d8d4b6363686ce68d39e54eb9a3ae7136364f689581b56565595b573455d51598373712d45675689d5b475749d5d535774d807760add9c28ba232ed8cd585390b8e6ce4e50d561555e5566ced9b38b5002d6b4d50035c48e5003940cea1b4e1013c64559d9584059d2568405a56757122ee88d7944f585674ccc2a7674c2d0acb503 ++
      wordBlock 18 6 0xd81b96c6ccdac736f1cdbcb5654⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m1146.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨345,
      wordBlock 18 60 0xcc0ccd61639a2169035b0af3260d4918d6d13ae7136364d9d93da25b0b73689d456f56d1d5d24e60e39b3939434f08d581d570555d955983b312bd40d762462ee90d63635c40d71235e4938404f0b5567056101584659d256840cc2b73280ccc035280d4c035302d5c435712d856f6280d8c0366882ee88eb1a4f585674cccc0b674c4f58d6846 ++
      wordBlock 18 2 0x36d6736f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m1146.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨346,
      wordBlock 18 60 0x5b0af5246d4bdb63632d2a4ba2635204eb4c3ae30eba44f68958d1565055951565655c135b0b7312acc91b3266d446f515cd48cf5244d49d35373d4dd3609dd82b763442d4acea0e3ab393c23570555d95ccd0f50b5d8918b5002ee90d50039400e5033ac61384056101681b5a10169595a56f3364d8c0d681dd4c0f611a2d40d3d63ccc0f3363 ++
      wordBlock 18 14 0x5b3ab30b536b253ce2cc3cb612acc8cf509dd8b18b48036878ea885a1616941⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m1146.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨347,
      wordBlock 18 60 0x36d656dac2d200b485368793c25d4918ba2635b44db1b396b13da25734566ca5b0b73266cdd27511bd456f515cd5d3357712e88cd48535614ea0e3ab395c1557657312bd48d752b5d8918b42d2d400b5ac35400e5003a86ceb1b4f1813c64cca033285d4a035300d5c4b615bd8a036300d9a24bba235e50eb1a4f585567459d33674cccc0f3363⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m1146.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨348,
      wordBlock 18 60 0xd9b58b4804d8d53dad5595969035b0af32602d204b63635204d6d139530e58c396b0e68d39e3536364f68957495656d5c545754d5d945b0b56c64d40cf511bd45675689d5b47624435614e42e39838e6ce4e50d581d59b3b568d2d6b0e5004f1813c645a06d695bcca173300ccd935280d4c036159d8a03611a358d4d7954f0ad3d63558d75285 ++
      wordBlock 18 3 0x330f2cdbc73133⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m1146.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨349,
      wordBlock 18 60 0x4d8d732602d204b63635bc4e68d39b28e79239e54eb8c3ae70eba44d9d957515983566cacc99b3712d4567515bd48cf5274d8d1367122e88cd585390b9561555e55660eccd0f568dd891b66ce2d0b4b5ad358d8d71035c48eb1b4e1015636559c158405611967495a1033280ccd935280d5c436280d8c036303d9a20b42eccc08d7955a11b3363 ++
      wordBlock 18 5 0xb7322eb9939822d214b585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m1146.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span1146 : BetaIrreducible9Modes.m1146.Ranked models[3]! BetaPrefixes.p331 130 136 :=
  (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))))


end Seven.GateBits.BetaIrreducible9Rows49
