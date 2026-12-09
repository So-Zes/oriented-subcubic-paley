module

public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows49

def input0 : Chunk := ⟨344,
      wordBlock 18 60 0x2d200b485565616903d8d80b6362de88da1936c64e48d39334eacc4d8c536364dd2937615656d5d945a5296c1d5b0b56d4ccc0bb32aecda073689cdc475113d4d9363642ec0cd43535214e6ce5735566cecc58f60ae2d400bba439400e5013a864eb1b4f0b56958d4a035286d4c03611bd8c00bba135404d7914f58b30aed5c4730abd8a1b668e ++
      wordBlock 18 5 0xb4352dbc936f239a1b50d5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m1162.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨345,
      wordBlock 18 60 0x5b6b0d41d5707732602d684b6322ed84dba339474e5ad4d8c936765606d5993573516c1d5b0b56d4c5b5933266cdc4b3716cdd2b3762d444f52f4d8d736702350d4e6ce4e0ad3903576556646d445766ce2d400d63239400ea1b4e1015840561096840ccc035300d4c1b6300d9d24bba135e4538424f189674a5a069695a2ee8cd505d847b6306 ++
      wordBlock 18 1 0x1682b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m1162.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨346,
      wordBlock 18 60 0x3aa256948d491b60ab2d8c8d48136870db19396b5374e4f6893daa5664d6c2a5b0b16d4ccc99b36a9cdc4b5073d456f5274d4d935681d5a27635cd9c08d435576575115d8918b5002d414d632358d8e5003a86ceb194f0b13c2d4f19167495a10d695bcca033360d4a035300d846f6280d8c00d7115610d681ad8474bba335415384359d3b674e ++
      wordBlock 18 3 0x15c1dcc1cce488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m1162.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨347,
      wordBlock 18 60 0xd457b52462d684da1c36e50ea8c4d8d9367655e45581b5656d5cd45765166ca5a5296c1c5b0b16c655b5316d5ccc0bb374acdd8b5033d41cf515bd48d35274d5b4756f1d823760add8d90bb6335215382b571155d95cc58f5075d891b63662d6a0b5ad35e4938404f0b13c644f19558405a1016843d4a0362802ee84d7915610d384359d3b674e ++
      wordBlock 18 9 0xba334e0cf3033cc1ccb4802d214e488396a33260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m1162.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨348,
      wordBlock 18 60 0x5a40f32602d8c4b6322de88da1939474e5ad3aa3136324d8d939024f6893daa5606d59035664d5d945b0b56c445b1933712d444f5274d5b4756f1d9c08d48539b39382b573555d155765566ced40d75075d43d7511dd82b8b42d2d414bba435e48eb1b4e1013c6456101681b5a1033280d4a035286d9a24b42939415681ad8a10bba335417668e ++
      wordBlock 18 4 0xcc1d736f6cc0cce488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m1162.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨349,
      wordBlock 18 60 0x39460b4812d8c4b7122dc58da1936870da31368ccda3439234e4cd4d9c9374e5606d595b5b0756c2c5b1916d5ccc99b3702cdd9b5274d4d90bb6335215382b573573163d43d760aed8d98b50035400d71235c58e5003a8655672559d958405610968405a10f30adccc033364d4a1b5300d8c0366892d0a4d6314f18b33664e10d674ed8a1b668e ++
      wordBlock 18 3 0x33073d4354b485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m1162.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span1162 : BetaIrreducible18Modes.m1162.Ranked models[3]! BetaPrefixes.p331 130 136 :=
  (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))))


end Seven.GateBits.BetaIrreducible18Rows49
