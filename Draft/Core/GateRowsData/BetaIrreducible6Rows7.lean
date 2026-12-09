module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows7

def input0 : Chunk := ⟨14,
      wordBlock 18 60 0x359d9381e4e20139594f2a53cad598d5668d94c0e5d13988d66b1a2d2a4bb6135204d6f136e90e42d39214e48d39b28e71239e48eb5c3ae9136764e4093da255bc557495640d59135656d5c645765166ca5a4696c648c91a32668ea263b618f34a3daa949d25ac9976526b4c9ad70bb59352a4e6f24e4695689576b166f28ed663d12976b26274 ++
      wordBlock 18 60 0x9b58ceb6355b3a3d95350b93885988ccb4853ad6d69038f6b4b42e2d6b4d5033ac6d3846559d9681d5a56e3cad948da52f698a166a1b2da24b6ce2db44b6d62dbc4b6f62eb24db4b36d8d36ce4db4536d64dbc56d125b6496d955b6896daa969925b4b96d325b5c96d8e5b64975926d649b6566da29b6926da59b6a8ba662ec68d42b35110d674 ++
      wordBlock 18 2 0x36b393795⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m2028.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨15,
      wordBlock 18 60 0x59a35d0f1746b1d8d1af586e074b83cae15bb8572e54c4dd2539024f6a956d155d2559035644d595b575915d9459b2969025a4696c2d6c0b9b9926ea25d0337640dd913782b5e9027a649ea647ad31eba4ac0bab0f6ad2a6b4c9af68ad033b5326dd94b8076e485b9236ed124da25391a576b166f26c079b91a6ed65d02bac07ad02bb52a6ddac ++
      wordBlock 18 59 0x2d446af65569037a40eb485af346bdad6c075b81e6e345b8d6740b9e033ac076d02eb4566d1acb552ee0334f0b556366c6b5b8466e99ad076b43dad444b5402e11b4db3936d64dbc536f24e449591b5b6516da25b6956daa5b6b1db1b76d2ddb4c76d6ddb5c76d92ecadbb656eda2bb692eda5bb6aaedacbb6b538814e5653cad598d56689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m2028.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨17,
      wordBlock 18 60 0x9ac6eb11aaf586e0f2b856ee15cb953032460d20438d20e6485244149d053641520454c91552459031644c595b18d90648d196b469928c91a32668ea263ac98ed863daa94912527496a265ac99765262449ad32b02ead2a6b4c9af68ad11bb5206dc64b7652e01db9216e48dbb192ed120e07a3b1a0e46854a98ed665dacb40aed4a9b76b2e035 ++
      wordBlock 18 60 0xc98038d10e35863a21a40e3cd18f6963dad9491ab485af694381d150b86233ac076d02eb552edca9b758c35ad8f2a63cad94bdad076b43dad503b744c327696d325b6396d925ba4975926d949b68a6da49b6966dacad226e4adbb652ed95bb68aeda5bb6a8342e0e5645233148d862f21a06e33008cc0a3a1e94c0e5c2b988d6630098c0a6b1a ++
      wordBlock 18 3 0x2bd95988ce6303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m2028.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨21,
      wordBlock 18 60 0xcc6ab33a2d42a757946c0b9ba89740cdd9037644dda6476a25e01d786b5e9027a469e9927a991eb4c7ad72b02eac1dab0f6ad206b4a9ad326bd12af68abdaab40ced481b5326e01db9216e48dbb192ed12cc91b3266cdc4b515bd49135274d4d935689d5b47601d783cab1596e349b91a6ed65e035ac07ad4a9b76b2ed64d40af6274d8e9366f2 ++
      wordBlock 18 58 0x7ad8ebd95d5b39eb5b7ae8abcd1af6b6e01bcc0b756f6d5d31b01d6e079b8d6740b9e033ac076d02eb50aed54bb5532e033cc0776033d88d763a56c6b5b8466e206b440b41dad444d856f6300d8c09da1b76c6ddb4b76d32ec2dbb2b6eda2bb6973636cd9db36d1cdb59d0f1743d9d1ac76345eacaaf586e0f2b8572e54ccc46b3159⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m2028.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨22,
      wordBlock 18 60 0xcc46b3159cc6ab31adcce8b50a90c91832660d2a434c90e348399214910527414d9054811532459031644c595b18e9064851923465ad1a34869021a46869928c91a32668cbda3ac98f34a3daa949d25a8996b265d949ad726cd2cc0bb3266cdc4b511bd456f5244d5b4766ca0e0786235d46b054a9189d23b59976b3301ed40af6035d89d366f2 ++
      wordBlock 18 55 0x332858f6566b630e344554b1a40e3cd18f6b65246d491b56d6d5bdb574c0e074542e188cf502ed80cf60f2d99d0695b9ab2b30add856f6285d8c036302d9a37674c96d2e5b4c96d725b6396e925c649b1926d959b68b3676cdbc762640d0b4342e0e56452361a06e3300970ae5ca99744e623598bca63029ac6a6b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m2028.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨24,
      wordBlock 18 60 0x350acd444356b0d674359d8e6354e07938814e5653ca94f2b55881570ad663559a356885cc46b31aacc6b733a22d204b7122ed84e48539234e5ad39b28e71239e48eb5c3ae9156d155bc559035644d595b5765166ca5a4096c2d5b1933246cc99b3749d40cf5364d5bc75749d8d9351ac2ed64d4a939bc9368955a2566f2cc07b502bd89d363a4 ++
      wordBlock 18 54 0x36b38e5033ad8f56ce351193885392215910d4bdb56d6d5bdb574cd806f301dd40bb6033d83cb6235d89c363a53540d56365a06d695bd846f6300d9a34b6d12db58db4b36d30db5c36d8ce4ad4db3936d14dbc53cd25b3496d125b6556da25b6973276cdb3b36d1cdb4b36d6cdbcb36f62d100ba1e2e998bb1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m2028.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x872a61cd18744222f2256b496d625c4897922686c9b1b26d70a6f12a86cab61310b4c4a8316b4c6f232d2d16d64606d19184656d1dac498d926764a06d295b4b5912da5518da1b5c8734a1dac888da227088bda2b61908da42f692b264b4b930b64cad319d11ca98ac6894a9299d8aa64319d91cad49bc9291a51a254cad86c6e1d128ac6e4274 ++
      wordBlock 18 60 0x2634523a291530a81d26348c4ce32b3923a491524981b2646d1794488d92276850b622338b586442d912b4942e256b09a1e2a461281d4a5654270852a242f2252b4c4ad31324c54931d24ca8945c49191b466491d124a46e1dad889da236488e922a648ae922c64909da4dad2a468aa602ac68aba2316b11959509d1467451a21474c532a214a9 ++
      wordBlock 18 3 0x999548e96454b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m3810.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0xa457296d1a7346a0f2a846aa159ab586c27445b59181b46461195b476b12636499d926f14a4612c644b5914636519d94c2d536a991ad66649a035681d9aa646ad85aba4700cdc0ad706b5cb4ba40ba94a8a744a9daca80d6a076a83daa11bab696c0f6b1326cdaa472a598d1b15311cad51a254cad536b198d2683d9c0f672d32915ba856ead64 ++
      wordBlock 18 58 0x4744d2b1b660799a1e6a075c4a9716b695aca99dac42bb19d9468d52a25c4c9b1d2526354a0752b6152d2d94a86a981c4a8a5b5a9d1045c49191b466491cd247449291b6606d991b6656d9a1b66c6da95b6a86e91ada50b69cadb02b6c1adb10b6c4adb16b6ccad465654274519d14b4c532a194a966359a0f16ae89c1ac72b29cdac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible6Modes.m3810.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨3,
      wordBlock 18 60 0xa5b469cd1a83caa91aab586c074b152c15ad06348195b0664822f608d9023a40a56c42701132445ad8686e1b5c870b61cad876b22236889c222f68ad862da590bda4a8992b264c2d932b64daaa40ba911ba744a9daca81daa0f6a846eac64ab696c076b03da9159050b4181b108d84274110b61b1b86d661d12909d294a9a856ead64ab68ac549 ++
      wordBlock 18 60 0xa9802a64906b41a1e12b2620f688e964036902b640f6908d6991bb32a299590686c281e8446e211b88e8a2ba2a656ea95b0ad844b4b840ba2035900ce42f292b2a9d10aa462ac60112a6227688d9223a48a9922ba4909da91ada52b695ada72b6c0adb06b6c4adb30b4142e06d6422f208e8826f20a074442b115304b4c872a61cd187442915c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible6Modes.m3810.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨7,
      wordBlock 18 60 0xb01d2c274b152f10a9c456714a9c5e531b59c846b23a5ca46b41aad1d334b4c640b990ad66649a0356a461aa646ad85aba4700cdc076702b5ca89a40ba911ba52a29cd2a744a9daca80d6a076a846ec033b01dac4c9c40bb10adc446f2035c846f2364c9bc74033d09c34689d1bca9159b153323a2d06b198d2683d9c0f6a456ea15bc46b741ad ++
      wordBlock 18 60 0xcac6f42f2d2a259cd2b1d272ba46b695902b6456d981b6656d9a1b66c6da15b6a06da95b6a86dab1b700d691ada50b695ada70b69cada80dac1adb10b6c4adb16b6cc2db32b7102bc83db2236c89db2636c99db40f6d08db42f6d18db4676642a594a966359a0f16b689c0f2706b1c27472b29cdaca457296d1a7346a0f2a846aa6f2aa46aad61 ++
      wordBlock 18 8 0x6a565ac64732b695aca5c4aa676b19db1b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible6Modes.m3810.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span2028 : BetaIrreducible6Modes.m2028.Ranked models[3]! BetaPrefixes.p33 6 12 :=
  (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))))

theorem span3810 : BetaIrreducible6Modes.m3810.Ranked models[3]! BetaPrefixes.p33 0 4 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))


end Seven.GateBits.BetaIrreducible6Rows7
