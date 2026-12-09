module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows13

def input0 : Chunk := ⟨199,
      wordBlock 18 60 0x36e90e01d39234e4cd39400e6ca39d28e7923a408eb4c4c0b932664d8c536764dd25374a4e11939024ed853c2d558d95791561015cd45765166ca59d31681d5a4096c2d5b5896d648c2ba32468c99a3ac98ee863c628f2b63cd2948da5286968665ac9973465d949807664cd99b2a6aca9b0b66cad9b34a6cd52ee84d7914e109674a94bd25cd4 ++
      wordBlock 18 60 0x35218da1e3a215515c54c19591658c0232f58d11a501e96878b6f12e648d50636a24db5c396b0e9923ad28eba24c0d930764cc1937124e401391254919536455c5957945644169185a5656daa8c3da3d619491a56d696d72602d982b662429932664cc99b4a6daa2d0b4b4812d8c4b6362de48b9022ed84bba235204d63635c58d79436864dba1 ++
      wordBlock 18 3 0xd8862e218ba8e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨203,
      wordBlock 18 60 0x2dc58b9022ed84bba435204d50035c58d7943644cdb1b39214e48d39b28e9023a468ea8c4c99936764dd2538404e11939024f1913c654f5855274559c957115644d595b5765166ca5a409691a5a561695b8c91a32668ca0232f68ed863c628f2b25244949d2528094a0e52f0952065a8c976526244992166a8b9ab2a6cad3540538425a10a6284 ++
      wordBlock 18 60 0x2e418ba8935210d5063620cd99036a24da8c3aa2ceaca3ad2ceda53b6b533064cd8137114dc4938454e40556d6561195b5b56d8d5d135758d624559d2169035ad256dad8ca1636d68dbda3a648e99a3ace8f1963d619491a548396d6e5cd09769262429891662839911664c899b4a6a649ab226c629b1926da52d204b4a92d400b5062d6a0b5ad ++
      wordBlock 18 10 0x2e215630395118e88554c1963608d11a54c82d214b6f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨204,
      wordBlock 18 60 0x35400d503358d8d79235e50d91336e90dd9439214e4cd39b28e7923ab30eb1b3ae9136314dd253b614f0b5563655b45571155e4559135656d5cd459b2969585a56d6c2d5b58a302e8c2ba32f68d0a634818eb263ba18f0b63cd2948da5286952065ac99734664cd9ab2a6c2d9b2b66cd29b354b4292d404bba1354053d6259d2a3286973526acc ++
      wordBlock 18 51 0xd48636878e88554c0d581e8cbd65a1e2d214ba8935b58d88336a24da8b39220e5ac3a074ea8b3ad2d30364c8d933604cd8937114e405515b55d315794564455b5b5758d69005a40d6daa8d0ba36f6943c652f2953265b5b980b660ad9932664cc99b4a6daa2d0b4b5002d8c4b6362de48d481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m3244.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨206,
      wordBlock 18 60 0x36e8ce11d39400e5ad3a068e9023a468ea1a3ac64eb1a4c0b932664cd9936324d8d936764dd25374e4e4093b614f5913da2540cd5234549115274558d9567655c4557495656d5d6458075674c5a10d69025a56d6c2a5b0b56d648c91a32668ca0233668ed863da2948da5244952065a1b9687262449a86e6b4c9b0aa6c2c2d405681a8f0aa5234 ++
      wordBlock 18 60 0x9510e5c639890cba892f694d11b3620cd992390b0e4883aa24ea8b3ad2d3da55456d58465744d5d93580b567125a40d6b4b5b4556da25b6956daa8c0aa30368d0ba501b948ca52469520e5a6496d725c649764e602d98a0e642d9b1926da29b694b42e2d204b5052d6b4b6362de48b9022ed84bba235204d634358d8d7923644cd9933686cda1c ++
      wordBlock 18 10 0x9b18cd01e3a20d30354e41553035657963058c8d63446⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m3244.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨210,
      wordBlock 18 60 0x4d9d939024f0a53c2d4f1913d64549115632558d956d15644d599357591601d5891168435a4096a1c5b0a96c2d5b191b0766c6b5b8466e205b9926e999bba26f689d03376205d91376649e01d782b5e2447a10dea647aa26b02eac1dab0aeac99ab481ad2a6b4c9ad416b902b446ed444b644edd12b744ee11ab9236e9024f0a9d993b41cee4cd ++
      wordBlock 18 50 0x4e9993da555b5958465686d5a1c569915b5c59b2566cd5a8656a1a5a86d6da26d119b5ad6e215bda57456dd44476119d88676871db4c76d6de15b79111e5ad7ad2deba27ae8ded95ac3d6b676adbc6b712af696d303b511ad6d6b5c4ae0adb940eec2abb2b6edad4c91933664d8c53636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3244.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨211,
      wordBlock 18 60 0x4f1953d64549115634558d95672561015d945891166ca5a10d69025a4696a1c5ad316c2c5b1916d646c0b9b0766c999b8466e201ba626e999d033741d9d28476641dd94786b5e28479215e8437a115ea1cac1dab0f6ad102b445af192bd12b41d2d444b5402dcd2b744add94b846ae244b9236e4c8b9b2ae902bb18aec644f18958436e109e842 ++
      wordBlock 18 60 0x4db393a664f449567055b595a1b568715a63573495d125a86d6b4b5b3496d125b6b5b0366d119b5ad6e115b8856ee81d44476119da1b76d2ddb4c76d6ddb5c78e91e95b7a86deb4b7ad6eb676adc4ab716af696d11eb491ad446b59d2d712b5c5ae0adb8c0ae443b9222e48cb9c4aecadbb696edacbb6b5302e4c91933664d8d938464e4093c64 ++
      wordBlock 18 8 0x790ad3ace5b0adb3a5780ade54cb82b2e68c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3244.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨212,
      wordBlock 18 60 0x4f1913c65549115274558d9567455b4557115640d59135891169585b0b56c656c2a5b1ad6e101b8816e219bb616ee91d07474a11d91376641da8976a2ddd9478075e1ad79115e4857a115e8837aa25ea8b7ae92b0f6ad102b445ad2a6b500af192bc65b41d2d0f6b446ed244b5112d4c9b5c46dd11b7652e11bb9112e48dbb192b501b5406e445 ++
      wordBlock 18 60 0x78565e549b521ae5acb9a3136d64e4053a6455b595794564455b5b5758566cd5a40d6a195a9916b4b5b355b0756d115b5a86d6b5d15b74a19d44075111d8867656ddb4b76d6ddb61786b1e4447a56deb4bac0a6b075adc46b901af696d303b59d2d6d6b6346d911b82b6e119b86b6e488b940ee903bb2b6edad4c0b936314d8d938404f0a53c2d ++
      wordBlock 18 4 0x568793a6056b256ac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3244.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 70 77 :=
  (((ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))))


end Seven.GateBits.BetaIrreducible24Rows13
