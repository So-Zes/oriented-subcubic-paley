module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible5Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible5Rows7

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x4f0b53d64558d9575155dc558135610159535755167495a06d68405a56db0ad6c6b5b8406e201b9826ea85d99278675e8407a201e99a7a971eb8c7ae72b0eead102b4c1af192bce2af3aabd2ab43dad133b5306d500b7152e11bb9102e4c94e5ad5c0559819b16b6e00dd095ac48ed1b5b5016e04e57055660e76242b12b7a931664e746d6e0de ++
      wordBlock 18 27 0x13c44761c1eb59ad48156f1560cdb0666e6a9d033af6a93c6c5595958505a161e898ad1a2b528af1b2e5084f48968da6e40dd19576a45e01eb5216ec4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible5Modes.m936.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0xb9016ec4c0ce9034e90d6b438c20e608537414e1054c11550458d21654c599218d10638419614658d1a56c69821a66a32808cb9a3ae18f2b63ce2948da52f69734a62809a86e6a89ac3bab4c1ad3a6bce2af3aabd2ab41dad133b5102d500b744ae11b0e5ae62deac48edc95b8138394318b1a3a23ac4aee05eb9120356914ed068da972566206 ++
      wordBlock 18 27 0x54b118e7252701912252901644e6b4c9b076d033b53c6ec448ca8252b09aa66b468ad4a2bc6cb9420390394ed25a91972165d959887ad035b5216dd95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible5Modes.m936.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0xcc81b3722d40d76246d9b39b1ad6e101b9826e991baa176649e8407a669ea5c7aa25eb8c7ae72b06eac3bab440ad3a6b500af192bce2af4aad076b44ced4c1b5402dc54b744b30adcca033364d4a035300d4d135374d5ac75712d5d47609dd856f6344d9c2b67496c5adb8037813ab123b5016e04ecc48f60de76242b12bccc81ea4c746d6e0de ++
      wordBlock 18 26 0xb9367336caf6ab56f1d8d71e8987aa66b468ad4a2bc6cd4ac35330d5cc9b9036ed8dd1957600de01eb5216dd95b807ae0ceb9016ec4cbb36b302b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible5Modes.m936.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0xd40d7601e0cb9833a40d3a435ad0e308398215304554116348594316648634418e10654919614658d1a56c69821a66a32268ca0232c68cb9a3aa18eb863c2d8f2b63ce28f3aa523698a026a1b9aa266ac9cc2b73300d44cf5173d4c035344d5ac75751d5dc7611bd9c28396b156d462de8e80e5c05cc48f6206d993a3a23970573320d5a465c95 ++
      wordBlock 18 25 0x691b8c98232a80cc8064d9149d054f19ad326c1d9b32b5113d49d3635c1950632a094ac26a0bd5cca53b496a465d959887a6a4ccc0af3722⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible5Modes.m936.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x5a36b3722d891b66ce2d0b4b5002ee90d50039034e58539634e78a3a86ceb8c3ae7138404f0b53c644f5915636559d957715604d58405650d59535755167495a06d68405a56f30adccc033364d44cf5280d4c035374d5d475771d846f6280d8c0367492e80ce6064e5ad5c05cc48f5095d8378b405356155c15cc4af33203901756912ec8d664e ++
      wordBlock 18 24 0xccaa0ead95a120da334f6ab635c2d4a0d73239420eb0b4f1b158505a16332a0d4ac353302d5a4d43535a44dbb44e0ad3d225991966ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible5Modes.m936.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span936 : BetaIrreducible5Modes.m936.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))


end Seven.GateBits.BetaIrreducible5Rows7
