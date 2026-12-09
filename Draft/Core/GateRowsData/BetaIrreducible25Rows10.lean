module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows10

def input0 : Chunk := ⟨14,
      wordBlock 18 60 0x358c4d63635c44d71235e50d913368ccdb0336c4cdb9437650e01d39400e50539c08e9023a468ea1b3a870eb1b4c0b932664d91936664dd8538404e1093b614f0b53c624f5855244549d15631559d1584057111601d58911674a5a069681b5a101695b8c0ba322e8d20634a98ea063c2a8f0b63cad940ce5234948da528094a125cd298076648d ++
      wordBlock 18 22 0x5856d69585a56630ad8f2a250f694bc252f298236648899a34b02e2d404b5ad2d8b8b7a22dea8b9022ee84d03335400d501⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m2299.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨15,
      wordBlock 18 60 0x5a10168425a569695b5ad316b5c5b5316d5c6c199b0ad6c2b9b1aa6c919b4816d2a5b8406e109b8466e201b8816e6a9ba666ea05bba16ee89d073741d9d24475205d84376201d99376911da7476a05db9477651e08d79235e840ac19ab266ad102b446ad402b501b41ced0f6b444ed440b53c6d501b5b46dc44b846ae11bb8912e440b9116e500 ++
      wordBlock 18 30 0x74a01d44076641ea887aa2ed470b9322eccdbb416ed1d4c91932664d99938404ed853c2d4f1893d62540cd5274558c55636559d95c4458075624459d25674a5a069681b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m2299.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨17,
      wordBlock 18 60 0x153c456d11634459921664c635c1932464cd1952466ca1a328695b1ad306b5c8c0ba322e8ca0232868d2a63a818f0b63ca98f2b65033948d2523694a125481968ce5a8196bc65cd198076628499b2a6a899aa326c85ac19ab246ad102b446ad402b902af18abc64b41ced074b43dad113b640edc44b7352dd12b744ee11bb9102e4cdb9b2ae902 ++
      wordBlock 18 33 0x6958943da52f095b5a56f6972065c8498236668d9aa226a8bad99ad674b5bdad711b610edd10b7446e0cdb9322e702ba402e903ba462eccd0cd9833a20d6a435ad0e6a83b6114bd85394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m2299.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨21,
      wordBlock 18 60 0x7a101e8427a201ea8cac19ab246ac99ab440ad406bc62b41ced0f1b43dad113b4912d274b5102d444b53c6d500b540ed6f1b644edc44b7346e11bb8476e244b9102e444b9336e505b9b2ae91abb46b30adcc2bb3280cca1b3300ccc1b3366cd2a73761ce40b3b61d444f5280d4c035903d644f608dd846b611dd85736280d8d73674cda46b6b4c ++
      wordBlock 18 29 0x334adda56f6b5b6c2b9b1aa6c6b5b4a96e109b8466e201b8816e6a9bba26f6a9d076749d1d48176101d8807620dd99376911da7476a05db9477651e08d79215e48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m2299.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨22,
      wordBlock 18 60 0x14bd052f6153c458d116348599317650635c1932464cd19524654c19b2868ca1a5686b4c8c0ba32868d2063a818f0b63cad940ce5233948d2523694a02528494bd256d1968ce5a8196b465cd197352628099216648d99b2a6a1b9a8726aca9b32b30adcca1b3300cd2073681cdaa73702cdd873902ced875303d5c475903d82376285d9a37674a ++
      wordBlock 18 44 0x1664065481ab286b5b8d2a250f694a0e52f095bda5a8396a125c849907664889aa226a8b9b06b3500cd5873880ce4035503d5c435716d64035910d8c63631ad94176688d9a336885da46f6b4bdad6c33660ce8833a40d6a435ad0e6a83b610f6883daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m2299.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨24,
      wordBlock 18 60 0x35e48d794368ccdb0336c4cdb9437650e01d39074e7023a408e91a3a86cea1c3ac68eb1b4c0b932664d8b936464d99937614e10138424f0a93c2d4f1893d61540cd5274558c55674559d9584057111601d5891167495a06d681d5a101695a5a56d6c1d5b57330a9cc2b730aecca033481d444f5280d644f608dd846b615bd85736485d9a37674a ++
      wordBlock 18 34 0x3744ceb184e999615b5857168455a56169595b1173686d5c435a81d6c4f6318d8c6b6488d9a236a8cdac6b6b5b2d400b5a92d6b4b7aa2e408bba12ee88bba42f688d03335400d501358d8d791⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m2299.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x310b4c488316a0c5ad31b28c7aa328cccb4b458b916d64606d181e4644119584656d1d5c498d92670499d927614a07528704a46129594a56d2c1d4b1812c654b5852d644b6954632519d9482b520cd4c2d536aa121e848ba12d68686e1b5c872b21cad8734a1cd4888da226088bc222f68abc62c1d8b696423390aa24a3392a264a8b92d2e4ca8 ++
      wordBlock 18 46 0x29464aa1e31a251d124a0d5463551b25487252329494a5352e12ac84d721394870ae22f48a9922b64908ae423592b224ace93234942e252a09518256a0962e25b58971025c48971625e489a1e26c60a41d290d4a5a5298d4a63629bc4aa192ac64ab1b2ae84aba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m841.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0x4a461295b4b0752c604b5912da5518c94670519c946ca51bc9474951d2948705252d4c2a530ad4c2d536a9901e640b991ac646b598a866441999266d719b9468075a075681d9a1a56a1c1a9186a981aba1700adc033706b5c888726a9ca8872a2dcb4ba407a902ea446e911ea52a29518a734a9daca83d6a11ba9182c033b03dac488b1322c4c9 ++
      wordBlock 18 45 0x2c5a947649281e51d399a1e66c6d9b5b6a865c072701d5c14b721c9c873726a1ca33729c2901ba52b695aca56b69cada744ea119a847aa519a9476a5a5b01d6c48db12a6ccadb36b5162e45b59181b460791910470b11c2d475712631498d9267649bc52870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m841.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨3,
      wordBlock 18 60 0xa560295b109c042f01122044c911524454b116b448ca123ca121e84b5a1a1b8687a1b5c870b21cac872b61cd2873521d94876b222368898222708a8662b618b0762da5908ce427090aa24a3392a224a8992a2e4ac992b2a4b4b930ae4c2da407a90d6a446e94a8a744a9d94a80d6a075a846ea11da9182ac65b00aec073b01dac470b1222cdaa ++
      wordBlock 18 50 0x657824f0093d428f10a46c44cd113384888126a049ab84aba1cd588bd62d6492bca4c8d932a6902ba42b6a074a9476c0f5b06aec4a9b12b6c4cdb32b412d604d70139404eb014a8056a015ad0634019100656c199208980227008bc022f608d8023a008e9024f1095642561096942918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible25Modes.m841.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2299 : BetaIrreducible25Modes.m2299.Ranked models[3]! BetaPrefixes.p33 6 12 :=
  (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))))

theorem span841 : BetaIrreducible25Modes.m841.Ranked models[3]! BetaPrefixes.p33 0 3 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)))


end Seven.GateBits.BetaIrreducible25Rows10
