module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible21Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible21Rows51

def input0 : Chunk := ⟨346,
      wordBlock 18 60 0x39614e58d396b4e60a39c28e78a3a830ea1b3ac64eb1b3ad31362e4d8d936464d99936764dd993c2d4f6a9567655d45581b5614d59035650d5993570515c44571515c645982968435b0756c645b5716d64cc91b3266ccd933681cda273711d41cf50b3d444f511bd456f5173d49135274d4c035344d8d736702d9c28b501394153c2a5a06b3366 ++
      wordBlock 18 32 0x2eac4b5852ea84db833aa2ceb4b4f6495d925a52d6dadcc8db3264cc9db36b1cdcc760abd84b4b4812d8b8b7012de48b7aa35204d63636870da3436c6cdb9336e8ce40d390b4e50d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible21Modes.m1090.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨347,
      wordBlock 18 60 0x396b4e6ca3a86cea8c3ab30eb4c3ad70eba44d8d936464d9d937664e5093c654f6a9567655d2558135606d58335614d59435654d595b570515c44571515d545765166ca5a06d68405a10d69425a5296c2c5b1916d4c5b58b30adcc91b3266ccd93374ed41cf515bd49135274d4a0356d1d827760add9b28b5a92ee853d62ccd9b5284d8a13674a ++
      wordBlock 18 39 0xbaf136b10e6c25a0ad6ceacc2d7529cd9b08b4852d304b5412dbc4b6f235304dad436bd0db8439e08ea0b5652d6dadcc8db3264cc9db5153d9d08b62e2de48d6f136870da33368d0db9436e84dba439214e48d39614e58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible21Modes.m1090.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨348,
      wordBlock 18 60 0x3686cda3136c0cdb1336c6cdb9336e8ce40d39214e4cd39434e5ad39828e70239c28e78a3a864ea1b3aa30eb1b4d8b936364e10139024f0893c2d4f1953da24f6a9563655b4558135606d59035644d5993571115c5457651660a5a10169025b0756c2d5b19336a9cdc0b5113d446f5244d49d3609dd82b76244d9c0b670a394153c2acca1b5284 ++
      wordBlock 18 42 0x5a62b3065cc1d7529c2dbd8baa12eb84da8436ccceac94dbd93da55660d5c125a6096c5d5b6956dadcc8db3260cc99332b6ccb9b36a6cdb3b36f6d49035270d4a9356d6d5bdb612d2d204b5052de48b7aa2e884bba435204d63635bc4d792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible21Modes.m1090.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨349,
      wordBlock 18 60 0x39334e50039b28e70239c28ea0c3a86d36364d91936664d9d939024f0b13c6a559c956d15604d581b5614d59535656d5c14571115d545759166ca5a06d69025b0b56c645b5316d5c5b593312ecc99b3364cda3b3716cdd9b515bd45cf5244d49d35300d4c1b5344d5b475716d82b7635cd9b2b67022d0a538425610d6842cc2bb3286ccc1b3366 ++
      wordBlock 18 37 0xe4ed2eb84e4ad55b59694b5b1a96c6c5b3496d02cc8db3264ccadb32f6cccdb3736d447b5153d4adb5336d5a3b5756d9908b4812d2a4b5002d8d8b7122e884d63635bc4d71636870da33368d0e42d39214e48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible21Modes.m1090.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span1090 : BetaIrreducible21Modes.m1090.Ranked models[3]! BetaPrefixes.p331 132 136 :=
  (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3)))


end Seven.GateBits.BetaIrreducible21Rows51
