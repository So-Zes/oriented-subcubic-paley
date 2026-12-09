module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows1

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x298d8a9182a864aa1b2ac64aba4300acc033316b4c63631e48cb1b440b9181b4607918404656d2035489812631498d52636499d927494a06d281d4a56129594ad652c604b1912c65500cd4270518c94636519c9474951d294840530b6101e840ba128084bda14a8870b61cac8734a201d888d64233908da42f090bca448892a224a8992a2e4c2a ++
      wordBlock 18 40 0x246a9215c903c4991226648aa1c318c4c9103244d1260449991c2a48565226448d914631870aa2488892362a1c903ca4489913264ca9240b8942e2540095a8256b4971025c48971625e509910268789b1b26e90a01d280d4a500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m2515.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x4a56129594ad652c604b1912c654b5852d64509c14632518d94670519c9474951d29495b52d2d4c2b530b59076642b590ae646b194a866201999266e91a07668981aa606a991aa896ae91ada5702b5c270712a1c88072a25ca8ba41da911ba447a9500a5b5a9c64a734a9d12a81d6a076a83d6a11ba8476a260ab196c073b03cac270b1322c6ca ++
      wordBlock 18 49 0x11360469811d604758994ae449991c2a471812b64508cd91aa64981926666655a3a46a215aa636aa21c8427264e9260a499a92f6a5b4a9712a744ea264a89d2a4cda9416a6f6b03c6c2f6b133ac910b3442cd13459d9181b460791c2d471911d64489812631498d5263649d25281d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m2515.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨3,
      wordBlock 18 60 0xad842da510bc042f61132044c9115204549116a045ad11bc848d21256c4b4b840ba128084bda14a885b5a1a1b870b21c2d872a21cac8734a201d880d6223688a022a1b8ab26402b908ce423690a0242f091bca4a1b92a224a8992a2e4ac992b2a4c2a930b69076a446e96d6a64429cd2a744aa075a81daa11da9402a918ab192ac65b01cec11b ++
      wordBlock 18 37 0x2268d8ab3013a00932024cd095202ba4126404ac98a8722a8891a229712a7182a074a847aa4c8a9336c0f1b1336c670b344c136405b5818d006640199206d70236008e8023a4093242549096b426f10a5602b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m2515.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨7,
      wordBlock 18 60 0x652a1999266e919dac681d9a2706a201aa606a991aa896ae91ada5701cdc076702adc0ad706adc27071221c84072649ca88a41da911ea5b5a9910a734a9cd4a744aa075a83d6a11ba8982a270a9326a6f1aa462ac64b01cec0f2b09c2c4c9b1b2accd2c42b7111bc457b1364c52a31712c6463211dc85672360c8d932918d02af4688d1a274749 ++
      wordBlock 18 50 0x652bac273ca4759260669819a6671225c993a499a92f6a511a9c60a8992a2f6a9336a505a99c2c670b2442c91bb3442cd13c4a1b1306c4d831366c644b195bc6d6f215cc8a172366c922324a9c92b72688c9a372959d0c0b4303d12b7454bd244f491ad246f495bd2c6f4b49642b991ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m2515.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨8,
      wordBlock 18 60 0xb69442f01132044c91152045491152c45ad11bc848d21256c499212d2e102e84bda14a885b5a1a1b868721a1e870b21c2d872b21cd2880762035888da26f18a86e2a898b0b6402b908ce423690bc242f2912a246f29286e4a8892a264ac9930b64cd2c446f1280c4d9314a8c5c431712c5c5b1b5cc82b7211dc8d932918d1a234689d1c4b4749 ++
      wordBlock 18 47 0x1ba2840ab291d0665424c80ad902ba40b592142e85b4a1c2a8aa224632c42af1360c4d9b215ec9223248dc94032688c9a372b18d1237490304bd815a8056b416d60634018d20656c1990066481b5c0765022f008bd8236008d9023a00932425ad09bc429580a56c2b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m2515.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨10,
      wordBlock 18 60 0x276b0a01d29400a6362a864ab182ac64ab1b2ae84aba4300acc033310b4c6323286d102e4606d181e47591201d480d52260498c5267649d25281d4a10129584a5652c604b1952d614b591402b500cd4270518c94670519c9467651d25474a5206d484052d2d4c2b530b710adc42bb111bc447b115bc4d931712c846f211dc856740abd12234689 ++
      wordBlock 18 50 0xc6d894031334409912266489d1232440c913449811c2a471812264500d54233518c54b49c42af111ac4d831366c644b1913c847b215cc9223248dc9a374302d1527454bd1a374710d240f4913d2a234a89d2d24942e256a095ad25c40971625e4899102686c9a1c268789b1826c6c9ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m2515.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨14,
      wordBlock 18 60 0x35404d503358d8d71135e44d79235e50d9133686cdba438074e5ad39c48e7923a468eb1a3ae91302e4c99936364dd2538404e1093c2a4f1893d614f5915033549d15674559d957495610158435656d624459d2968425a569695b5b0b56d648c0ba32808cbda34818f0b63cad948d2523694a12548196b265cd4980766284992366a899ab2a6cad ++
      wordBlock 18 41 0xe42b5407a30359407a62832d414d71636870e9033b6a930764d8c53a664f1955246561195b5c5a10e32858dbc6501b94a0e528695b5a5a1c980b6668d9aa2e6c2a2c0b8b5002d404b5ad2d8d8b7122de48b9022ee84bba4340ccd500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m2515.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨15,
      wordBlock 18 60 0x540cd5274558c55636559d1574956101595b57591624459d25674a5a069695a5a56d6b5c5b0b56c645b591b0766c2a5b0ad6c2b9b1aa6d2a5b8426e201b9926ea25bba16ee89bba4741d9d84076205d8837664dda6477651e1ad78911e4857a109ea64ac3dab266ad326bc62af192d11bb4912d440b5326d501b540edcd4b744ee445b9336e6ca ++
      wordBlock 18 44 0x74a19d4467621ad6d44d8c5524656d7168435ad2d6c2a6d215b88574919d846786a9e4887a10de8837aa2deba27b6aab0f1acbdab302ad116b505af196d246b5b5ae302b9322e503bb19532664d8d938424e1193b614f0a93c2d4f1893c644f5853d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m2515.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span2515 : BetaIrreducible24Modes.m2515.Ranked models[3]! BetaPrefixes.p33 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible24Rows1
