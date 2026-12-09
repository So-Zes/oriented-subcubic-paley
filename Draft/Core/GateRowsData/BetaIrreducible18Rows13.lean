module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows13

def input0 : Chunk := ⟨204,
      wordBlock 18 60 0x36e50dba437650e42d39214e48d39334e50039b28e7923ab30eb1b3ae91362e4d8d9374a4dd853b61558d9571155d2557915640d595b57351601d5a52969585ad716c1d5b0b56d5a8c8ba32368cbda34298ea063c2d8f34a528694b525a1996b265d949921664cd99b2a6a8b9b0766c2d9b3326ccd2d0a4b5012ee84d6314f589674a94bd25cd4 ++
      wordBlock 18 40 0x54d7234f12d200b9aa3446cd6d63620cda8b3aa2d30364c8d937114e401399254d91594b56d71635c5a40d69485b6aa32d68f21654f196d7260cd98b52641d99324b4812d400b5a12de84b7aa35204d6363644cda19368c4db03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m3268.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨206,
      wordBlock 18 60 0x358c8d63635c04d9033664cda1c368d0db1336e8ce42d396b4e7923a068e9023ad3133664d8b936364d91936664dd39382a4ed853c64541cd5234549d15632558d9567655c45581b5644d595b5664d5c445891167495a10d69025a56d6c1d5b0b56d4c8c8da32668cd9a3b618f68a5244968725a33989126a8b9b0766c2d2d4063c2a948d26a1c ++
      wordBlock 18 52 0x8d0d4b43554d7260ab2e6a8ba893446cda8936a2ce48839694e7aa3a648ea8b3ac0ceba34f695564657571662a59c4967925a0a969485ad2d6d955b6956dad8d0b63c649406e521c952265b93970725c64980b6641d990b66c649b688b4812d2a4b5ad2d8b8b6362dc04b7112ec04bb61340ccd481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m3268.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨210,
      wordBlock 18 60 0x571115d645807562445a10d69025a8716b5c5b0756c2d5b531b0666c6b5b2466d205b9926e991ba896f689d0337464dd244749d1d9927690dda64769d1db93786b5e4857a10dea647ad32b02eac19ab0aeac3dab246ac99ab481ad326b505ae40ad0f6b444ed11bb4912d481b5326d903b744ae0cdb9236e902bb4093c2a5a069d993b8476e505 ++
      wordBlock 18 40 0x4e8c5b5a579696d64655b595a1c569115a73598a96a1b5b335b5ad6f695da1c76d31e95b7a6a9eb4b7ae8eb676adc0abda5b5226d676b5b5ad712b90b6e489b9c0933664d8b936364d91936664e4093c64559d956d15606d5913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m3268.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨211,
      wordBlock 18 60 0x548d15244559d9581b561cd5d6457651624459b29681b5a409691a5a8716b5c5b0716c2c5b1156c645b531b02e6c199b2466e991bba4740cdd28476641da6376a31dd9478235e0ad786b5e24479215e48d7a101e91a7a992b066ac3dab266ad116b902af10abc65af34ad274b5102dd94b9236e6cabb116ec65bb32968427610de842b41cee445 ++
      wordBlock 18 56 0x6d1d56a43796953cd255b595a1c569cd5a74570715cd25a86d6dac5b6b5b4406d115b4856d6b5b9126e6a1d4407656dda1c76d31db5c78695e5ad7a56deb4bacbdab4adadc1ab712adc5abda5b435ad11eb4c1ad672b59dad6d6b5c4ad716b8196e465b9c0aeda5bb6b533664d8b936364d919374e4dd9939024f1093c65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m3268.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨212,
      wordBlock 18 60 0x4dd8538404f0b53c644f1955244558d956d155c4557495610159035644d5c445807562445b0b56c456c6b5b2866d205b4a96e201ba646ed85d28476101d91376641da8476e51dd9478075e1ad79235e8407a20dea64ac0bab0aeac3dab445ad2a6b500af192bc65b444ed11bb5326d711b7112dd94b8336e11bb9236e4c9bb116ecd5ad406e445 ++
      wordBlock 18 57 0x1521eb5a193a3174079d54979526b475ada193036540d956d6568c55a4456d6d69035a52d6a445a9916b4b5ad656ccd5b355b0366d101b4456d6b5b9a86f6b1d0367656ddb5b76d8de5ad7a561e95b7ad2eb701adc46bcacaf6b6d0d6b4c02d489b5b5ad6f6b82b6e1adb9196e489b96b6eda5bb6b2edad4d8a5362e4d8d93749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m3268.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨213,
      wordBlock 18 60 0x55b45574957351664259b2968405a4096b5c5b0756c2d5b1096d4c5b589b0666c1d9b2466c999b2866d205b4a96d6a5b9926e6a9bdaa76e45db9476e85dba477651e4857a101e91a7a569eb5cac19ab0f6ac91ab266acc1ab481ad2a6b902af34abda2b41dad440b744ae01db8336e485b9236e4c9b9b2ae9024e109674a6ee85e842b7352e4cd ++
      wordBlock 18 55 0x2d31e4e8c5501e54c19d11eaf216d6815491956d655c595910568c55b5c575716acc6d101b5a174a19d39475101d87076d31db5c77691e24078e91e4407a6aab666adc1ad0d6b447ad246b4b52d306b59cad712b5c5ad910b7692e0d5b9226e702b9c4ae918bb235362e4d8d936464d99937614f0b53c424f6a95636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m3268.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨214,
      wordBlock 18 60 0x4f0b55672559d9571155d25581b560cd590358075664259b2967495a4096c1a5b0756c2d5b109b0666c6b5b2466d205b4a96e201b9926ea25bb61740cdd07675205d91376649da8976e4de01d7a069e8407a20eb066ac3dab246ac99ab4a9ae40abc2ab40ced113b446ed440b640edd12b9322e51dbb1093c2a4f18968426e109d993ad406e505 ++
      wordBlock 18 49 0x1b5a5b82ad36ce4dc1956d65686d5a3356d6d5cd25a0a96da55b6b5b4406f695d15b75101db1b76d2ddb5b782ade240796b5e9587a56deb497ad2deba3acbdab666adbdabd05af696d246b4c1ad470b5226d672b59dad716b9222e489b96b6e702b9c49362a4d99936764dd853b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m3268.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨215,
      wordBlock 18 60 0x5606d58735640d5913571115cd457651624459b29681b5a10d6a1c5b0716c2c5b5296d4c6c0b9b0666c1d9b2466d205b5a96e201b9926e6a9ba646f689d033761cdd91376649da7376e51dba176e91e2447a10de8807a20de95a7a911ea647aa2eb02eac1dab246ad2a6b500b444ed11bb4912d711b846ee6cabb191674a6ee86b501b5406dcd4 ++
      wordBlock 18 50 0x4ebc5b5605a90dd5a1b591ae08bb82ad3cd2568715a735a40d6a1b5b6a9b5a17606dd95b76871db1b76d71e0ab7856de9aa7ad2dedaaad99ab6f1adc06b8d2b4b52d300b5226d676b634ae488b9226e518ba402edaa4c0b9362e4d8d936464d999374e4ed855234558d9567655b455749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m3268.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

theorem span3268 : BetaIrreducible18Modes.m3268.Ranked models[3]! BetaPrefixes.p331 72 80 :=
  ((((ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))))


end Seven.GateBits.BetaIrreducible18Rows13
