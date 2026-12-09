module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible0Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible0Rows7

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0xa3c8414b10eb218a8920ae4833922024888922a248ca9234a9a64aab26aaf1ab46815ad05b58195b0765022f608e9026f10ad842da510bd846ca12d2c4daa840ba1cad8734a203589bc62a1b900ae403391b2a46f2932b6911ba5b5a9910a9bc6ac64b09c2c6f28a3caca74046b416d106d6420f60856c26f20b6884b4c852a616d1a5b46ab1b ++
      wordBlock 18 58 0x458c20ce1065694600558443948a2a22cca858ba221e8922226c9932369260a49929d1aa819ac9108a3281b6109b284d9485aa626ca04d7013a40952425611264a121e848ba22808ab264a33a7192a460a9326a518b11c2cd1207656101d840ae201e900d6448d91b3a9913a646aa264a899aa274b1b3ac6f1b1bd810d60556421a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible0Modes.m4806.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0xd1525a68971e49c7aa729d29a64aabc6ad1ac5aa71d5cc75934d12652a1999267651a0766b695c076706b5c27072a25cdaaa446e96d6a83daa11ba9bc6a918ab192c270b1326c6cac42b714a8c5c4b1b5cc8d932918cad6740add2d2d96a969e8a9ad1b29d32d1ad353194a96b689c67671a2696d1a6c6eaa64aac6ec274c72b71d12ca46b4b4c ++
      wordBlock 18 60 0xb2442c913c9223248dd240f4910d244f494b65a06ca44cb409948170eb1cd94a9b2aa902b09131559c6d87290266e91aa8972221c992726aa9c64a9182a4c9a93c6cccab344b1310c4d731364c9d272761d1c499dad68999a274689d9a3a471235c4a9716b69912a644e991aa646ea266a89d2a2f6b1bdb1913c646b195bcad6f448dd12a744ad ++
      wordBlock 18 16 0x70656a0cec458d9666b2c4f2c8d64981926669215a48869235a5a5a491a9260a499a92d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible0Modes.m4806.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0x920ce48889232a48f2c5aa71d5cc759016d60656c199206d701dac08bd826f10a56c2b590ad842da510bd84549116b446ca12d2e14a885b5a1cad8734a203589bc62a1b9122246ca932b710adc456f1712c6d73215bc8d932918cad672b61d02b74749cb46b4d4c05b441b59083d8215b0b68840f612d3214a985b4626f2c52a71b59d2d334cad ++
      wordBlock 18 60 0xd0c4028ca10e522ccad34681ba48887a24858922224c9932371b64c92072518c95274888d244228ca06d84216309b2a182b89b2b1559c6d8413ac0958425a51264a121e848ba12d6928ce4cd2c4c431364c8c632749d052f47120ad7046ce11bda101d840ae201e900d644a991b3a46f6c644f191acad73448dd12a410d60869428f29206e482b ++
      wordBlock 18 4 0xc458c1163083384195⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible0Modes.m4806.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0x24e5093a424eb0a7a245101241d490b524604952525615353316a9c75731d6424078902e256b4991826c6c9d9428074a0352ac6caba42b694c02b318d8cdaa440791c2d480752b594ad852d64509c1467651d254b4bc42b7115bc52a31712c6d73215bc8d932918cad6740add2d2cc3ac455672d1a288d8a91a2b688c236509d1454952d334b4c ++
      wordBlock 18 60 0x336491260499994a33c92234910d2448c39445584a21e336511b61509114a74c6d87290226e90a41d290d4a51831ea91d644a1c1482b520cd4870c4c431364c8c632761d1c48902b2644c991a266489d9528078a033300d4c036440ad201e480cd20764899922744ad6d402e500d54076c644b1913c646b195bcad8f448dd1524922e24c409318 ++
      wordBlock 18 10 0xc458f1c85c8234a833451c11761cb2174d0232440c992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible0Modes.m4806.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x99220b2362ec0cd39434e90e3a44d52535614e0ad5549590b566468e34a581b97216621e9a32a68d22c0b8b5002d6b4d03335400d7923640ce5003a408e91a3ac6d302e4c91938404f5915274559d958405a56e32808d2a63cad94a0252f69807662809ab24b3002ce90dd9538078e3004ed8d503555101644059526302b8e20258809634a66ce ++
      wordBlock 18 52 0x3487934359a0ace62e570763a333ac0cedac559195b598dbca3c85388b9541d8e0ccb03334074d195380b930334c58d501d8c0ce602e9833a66d62d8d8b7022de88db1336c6ce5ad4d99936765656d6c2d5b1116d4c5b59232f69686e5a8196b466c8d9b2b4bda536440e903549196b4b8d21656d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible0Modes.m4806.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0x4d585382b55525641d590b566466d9d9b6816daa5b7a26dea9d19575a05d689b6992dac9b6b46daf1b6c4ee0ceba912ea644c0b932664e1013c2d549d1567656101601d59d2568405a56db2666d205bba46f689d48176201d99277651e24479235ea89ae40abc64b5402e244b9401e646aec0d342d4d1013b6355101644075e49e246b9b3aeb1b ++
      wordBlock 18 49 0x1682b7a2a134354e0cd5c1d598b9e7aa56d655b5c6c695edacadbc6b6f2adc0ad0d655075303354075e2665656d6c2d5b5316d5c76a05e1ad7a911eba4af40ad11bbb32aed1a4c9815240549196b5b6c981b48574919d28079205e488ac982b300b491ad270b6442e903ba4613549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible0Modes.m4806.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0x1456c61ad8e34a581b960ce5c859887a68ca9a34ada44b6b46daf1b6c0ee0ceba912ea640ce9035ad0f68852f615b4456f119524695b1ad32302e8ca023481940ce528095bc6601d99b2a6a1b9ab26b500af192d244b49d2d500b5b46d903b8912e5000c58c51958e0aebb030ed8c50f61765466ce8e202503595216588099b3a6880ae992e6ce ++
      wordBlock 18 60 0x9487a682b9a2a0555918eb25c1d988b836f10dbc837610de885b591b6a86dac8dbc636f28f216b6d1adbcab7020c52e38338c0ce602e99b5ae6d60cbd835490d584539414e9068ca1a64a5a8196b466cadac19ab4c9af40aec44bb4483dac0f6b456d61ad6634808d21634a88d2b656f6992026488ac982b264b491ad712b6442e900ba40ee918 ++
      wordBlock 18 1 0x2d318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible0Modes.m4806.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0x6da25b7926de89b7aa74655d68175a26da44b6992dac9b6b46daf1b6c6ee0ceba912ea64cc58f3d02cf44b6caddb40b6d12db5336d5cdb591b1ad6c999b8806ee91d07675205d88076649e24479235ea89ac99ab902af192d500b644edd12b846ee244b9326e500ccd933902d52075712d644f6300d923767497991abb03d7215dd95b9b3b3b63 ++
      wordBlock 18 60 0x7a2a2b470d4c61e7aaaebc75d5c6c695edaa7b6b2b6f1adbcad0d6d6d675b5cd852dda8176e91ea44ac3dabd02bb112ed1acdc0b3749d456f5681d82b5b2606d201b4856d2a1b5ad74919d270749d9d28079222b260acc02d246b49c2d2f6b4c02d910ba402e903ba462e91bcd21734a8cd2b73500d64436488da4036903da463695b6d9d9b681⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible0Modes.m4806.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 18 60 0xdad6430f61456c61ad8e34a5c859887a68d2cf40b3d12db2176caddb40b6d12db5336d640ce9035ad0ed843da20f6a852f6166485d9419524695b1ad306b5c8c0ba3280940ce52809520656d19734a62809921734a9d4c035481d5c4b615bd8c036b4c0c58c51951833b5c850c6b43b631765466ce8e20254859620266ce9a2033903ced8f5485 ++
      wordBlock 18 60 0x16d645b5c1b5306dac8c3da36ce8db4636f18dbcb5b49d6d335b59d6d735b64d852f63188e0cf5c8d8c0ce501d9523658f2980bb3913cec0f548d0cbd8539414e90595b1a32a5a1b96b465af1cdc0b3749d444f5364d5a0760add9c0856d615bda34808d21634a895bca56f6992026488cd21734a8cd4035910d92236500da4036903da4636b49 ++
      wordBlock 18 9 0x2521e9a0ac63ac97076622e0dbc436f20dd845b4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible0Modes.m4806.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span4806 : BetaIrreducible0Modes.m4806.Ranked models[3]! BetaPrefixes.p33 2 11 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8)))))


end Seven.GateBits.BetaIrreducible0Rows7
