module

public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible14Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible14Rows4

def input0 : Chunk := ⟨7,
      wordBlock 18 60 0x72a35caa9a70baac35ab19aac74b16ab161ec5c4f171ac8bc7463368695c1aa721c1c888726a9ca88a435a9518a7442a0f1a9182a470a93c6a518b11c31310c4c63135cc8c63414bd1a219aad6a191caad72eb69512ab1daccf6c5c6f175bc9d6f428966aa2acf1666519bac681c1a8606ae95c0a8a44629cd6a81c2c4cac42a32361c9d67474b ++
      wordBlock 18 22 0x64079999272d2e911ba7652a11bab696c02bb1327101ec5b5b1712c80d72364d00cf40add1b2b46f2d1d25995c6a875ca2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible14Modes.m870.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨8,
      wordBlock 18 60 0x969429591152c48f21252c49aa8487a12a884b5a1a1e888d62af1908ce42f292a224aca930ae4ca8c45731310c4c632159c8c632761d0aa346880a5921aad928b64aad933db175bc9c6f275bd0a2414d60565023590a58429a510b2844f2868ba1aa88707a2cf1930cf1110c5d732718d022044ca870ba2a1d8b0d64288c42a32361d02a3474b ++
      wordBlock 18 17 0x21dacc80d72364d00af4033d02b4286010b3b1713c5c6b4070d18cc13ac056b018d608e9424f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible14Modes.m870.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨10,
      wordBlock 18 60 0x475712635499c1281d4a1c12c1d4b5854670520ad4833521c1494bc457312a8c4c431318c8567414bd0aa34688256489bad328b529644b0d92c76531db4289d0d24959429874a7182a8d4c62b32ea9175c470792961530cd4c70c44432359c9c634088d0d2c961e26eb0aa1d2ae94c5aa318ccca2b458791c2e49d65286051d2f10a8c9d6740a8 ++
      wordBlock 18 20 0x4a19929a551bcb16d6c5c4b40add1b2919944b1d14cf2c5c4f171a25460979426878a43529694a635310ad181e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible14Modes.m870.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨14,
      wordBlock 18 60 0x2d0b8b62e2de88bba23540cd794368ccdb0336c4ce41d39c08eb1a4d8b936464d99938464f58558335a0756c1d5b532322e968ce5a8196b4662859ab2a6c1d9b234bbad3986d5c365986e3a2d8eab4b5a22e8b8bbaa3544cd5944e1993961561d1694c94b465c33973c6628d98b28b5022d6a8d63339408ea1d4f0b9563356111695c8ca063c2e ++
      wordBlock 18 22 0x394013c2d56102328094a0252f6989126a1b2eeb0d4d135440e4ca4e18139a256651674b59d6633619735a5cf298a22634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible14Modes.m870.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨15,
      wordBlock 18 60 0xb8461362e4d91936664dd853d61560cd674c5a0756c1d5b531b1aa6e205ba666ee89da7476e51e08d7a912b446b41d2d0f1b53c6dd13bb112eccabb40aed1a571d9661b6c101bbad74101e040ac402d040b71dae0404e19939614f119661d6e199bbaa761d1e0447aa16d513b840ae51a4f0b95633561115c746eaa5d9947aa36d103b5346e4ca ++
      wordBlock 18 17 0x1baa857651d8407a102e48db9401386059c69674b59d65b0a86e181d046741c2b5aab41c2d510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible14Modes.m870.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨17,
      wordBlock 18 60 0xceaa621d16110684498a22d070b735ae1180ce8839aa14e5058d11a32a322e8ea063ca9968ce5a8196b466aca9b0766c859b2366ccaac19ab446b41d2d0f1b444edd13b9112ec44bb32839a41564a3aad973dab040b4102d4d2b810035a20e584559418b2a3a2e94b46628d98b2abc46b4112e51a0d6a852f11534464ca1a5723281ac11abc66 ++
      wordBlock 18 25 0x38600ce9468850e6963aa80c99859031644c64851a56e3da28f6aa528094bda5d9498a026a1b9ad72b4a9b40ced0f6b8076e11bb9236e500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible14Modes.m870.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨21,
      wordBlock 18 60 0xb846330a8d4bc75633d846362886c199b1aa6e205b9aa6e999bba2741d1db9478235e885ad11ad074b43c6d113b5112d4f1b7346dd13b846ae444bb40b36a9cdd875303d5a07611ad85736302d8d73668dd9c0b674c6eeb6dcf6d42036100d9c6f675b6c205b86674111d874b544ee102cc20732a9d8a35b9a26eaa5d844b440ed4d1b932b3281 ++
      wordBlock 18 14 0x7ad32d033d8075e88dad19b53136c2a1b8607a571ea1dad6aabc2eb41c2d510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible14Modes.m870.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨22,
      wordBlock 18 60 0x14e5058d11953068ca8c8ba3a818f2a65233968ce5a819b0766c859b2366ccacc2a736a9cdc0b3761d5a07611ad85736285d8c0b668dd9d323aad970da5cf6cc2033100d42035100d8203671bd9d6c35a20e58452d11565062ca970ce628dcc2075703d8a37675c0d6a839a214bc454d116650695c8ca063aa98f0ba6a1dccd875103d5c4f634c ++
      wordBlock 18 14 0xcca033300d8077615bd8c0058441940a5c749735a6288cc2a36103d84636288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible14Modes.m870.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨24,
      wordBlock 18 60 0x36c0cdb1336e50e41d4d91936664dd853d61559d158335a0756c1d5b5316d5ccdaa73702cdd875113d4c0f5681d8237611ad85736285d8c0b635cd9a376702d9d30ba2d570d95c76cc4035080d44036100d8a276349d9c6cb5a22e8b8bbaa3544cd5944e5853c46570cd694ccc2073102d8a34b5aa358cce50239c68ea1d4f1995844cca07671a ++
      wordBlock 18 13 0x16840cc2b766ca2ee94d4d135441386059d2d6759d8a20b42e2d8b8da33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible14Modes.m870.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

theorem span870 : BetaIrreducible14Modes.m870.Ranked models[3]! BetaPrefixes.p33 3 12 :=
  ((((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)))))


end Seven.GateBits.BetaIrreducible14Rows4
