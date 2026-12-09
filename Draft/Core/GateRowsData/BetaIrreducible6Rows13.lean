module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows13

def input0 : Chunk := ⟨241,
      wordBlock 18 60 0x8ed926b59ad216b900b6102d910ba10032f20d3243b610ee883d611765065ad19d3069921ab286b4c8cbca3aca8ed863ba28f3463cd28f68a5ac997652668d9ad32b0f1ac3dab481ae11abcd1af34ad6d1b9236ec6415214579519b3a50359891ad035b5216e8461635859928ca02528094bca6280b734a5cd19ab2ab446b734464ceb911ae4ce ++
      wordBlock 18 8 0xac0d65b590e40058401611859001a4623260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m3324.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨242,
      wordBlock 18 60 0xb5b5ad840b806ee840ba40c38460e40839921640c68851a46869958ce8a5a1b9b0b6b0f2ae11ab902af34ad481b6346e01dbb34839030ed8c58851765466ce1a11a3b638f58e5035976566246ad0aebd13b40d6e246ba11852f214bd8599219324654b8ca023cad948da528094bca52f698a026a1b9aa26b440b5102e4400ce8858d1b84685995 ++
      wordBlock 18 7 0x25b591a40069038c2b66b4b9b0aeb840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m3324.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨243,
      wordBlock 18 60 0x1a46e5a88b6102d910ba102e900ba40c32f60e3443ba215e505913165645d94189106b4c8cbda3ac98f34a5244952065a1b96b265d949ad72b076af2a6bcd1af68ad481b5b46d903b9b2aecd20e40c62461ab3a302b8c8ce3b63ac0aeb42bae40ee01eb891865491952e52369aa22b440b41dad440b744ae440b940c58d197346dcd10cd8e6ace ++
      wordBlock 18 8 0x96d665b5b96d72b033b80b859101a4006918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m3324.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨244,
      wordBlock 18 60 0x1910069031ab263b649b0aee9030ed843ba21553059031644c595b196b0674c1a64869951ab2a3b618f68a56f19765262449ad326b5cac3cabcd1b59d2dc64b9236e902bb192ecd20e40c53a5162163d63ac0aeb903af44ed0350ce9033a58ca02328594a025cd298a026a899ab26b440af182d440b7442e11bb9100654c9ab2adcd1166565285 ++
      wordBlock 18 5 0x2ec2bbb0b6d01d0ca006300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m3324.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨245,
      wordBlock 18 60 0x9ad2ebc2db6102d8d2ba102ec600e11839021491054441640c5959196b069021a46a32f298912b846b5326d8d1b7652ec640d52c39030ed8c5d9519b3868461a35a3b639765666cead0aeb903b9b3ae8460cd9033a516358599219324654b8ca0232858f2a23cad948da528094bda62809a86e6a889aa26b440ad112bc60af192d440b91025285 ++
      wordBlock 18 2 0x164423da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m3324.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨246,
      wordBlock 18 60 0x8e9825a88ac0b6b840b6102d910ba10038d10ee883da21640c59591765065ad19d306aca1ad323ac98ee8a3d618f68a3daa943c65a1b97652648d9ad326b5cac1dabca9af346bcd2b59d2d903b7192ecd20d52c39030ed8c66ce8ed8e50359521666ceae40ee01e9aa226a89ad102b500b5102d446b744ae440b940c58d197346dcd11933ae446 ++
      wordBlock 18 10 0xac0d630f68dbca5b5996d6e5b5cb80b85840164406918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m3324.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨247,
      wordBlock 18 60 0xacc02b840b6102d846b8c02e840ba402e9030cbd83ba21640c59131656c674c1ab286b4c8cbca3aca8ed863ba28f34a5a899ad326b5c9b2b66cd2ac6aabda2b59d2d6d1b8076ec640e40c588517654624619b3868468f58e5d959891a66ceac0aeb903af44ed035b891ae84614bca3cad948da528094bca6a89af1925cd19ab2add13b84685995 ++
      wordBlock 18 11 0x25b59ac0cc38400e20069001a40c6ac98c9823b64989026c2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m3324.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨248,
      wordBlock 18 60 0xae102d840ba102e900ba40c32f60e34439020e64859031ad3232f68eb263cd28f68a5244952065a1b96b2662449ad726cadac3cab902af34abda2b5206d8d10d52c39030ed8c5d95189186ace8c8ce3b638f58e503597656b42baf0aebd13b7656e01e19324654b9734a6a889aa26b440b41dad440b5402dcd2b9102e4c9b940c58d1166566ace ++
      wordBlock 18 8 0x96d665b5b96d72e02e0e20069009687a5a88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible6Modes.m3324.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨249,
      wordBlock 18 60 0xac0cee02e0d4003ba414918550018c0063031940032f60ee8856d115e5065ad19b2a3da2949125ac99b2b6bcd1af68ad6d1b9236ec64bb44833030ed8c53a51521462461ab3a302b8c8ce3b6397656b02bb807833a40d6b232808ca163ca894a0262809a86e6a89ad102bc60b5102dcd2b7442e44019532523397346d074b7346e44494a166ace ++
      wordBlock 18 5 0x6b1b16b246b1abb0b6602e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible6Modes.m3324.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨250,
      wordBlock 18 60 0x8c2b632358cd923c60943ca50f60d11839021553059031656c6244196b469921a65630a98f68a527495b465d94989126cadac3cab4a9b7192e902bb192ecd20e40c58851911866ce8f58e601eae40ebc2baf44c33640ce9435ac0d6b632808ca16528098a02b440af182bc64b43cad0f6b5102d446b9400654cb846ae4441665464ce94a16e4ce ++
      wordBlock 18 7 0x26364b406eec2db4076e02e0ca006300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible6Modes.m3324.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨251,
      wordBlock 18 60 0x9687a6b5bb4902d710b6102d846b634ad8d6b6442e8400e11839020e64854c91891065ad1a4686b4c8c2a633a28e99a524495b46668d99b2a6b5cac3dab481ae40ad274b8076e244b9236e9020cc0c3b6315e5466ce1a11a3b63952165635ac0aed485ba11835ad1634858d6193263280948da528094bca52f698a02b4460cd8c64ce9ab3ae4ce ++
      wordBlock 18 8 0x94566b8d2ac0ced01d0e4005840164006918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible6Modes.m3324.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨294,
      wordBlock 18 60 0xb9b5b3b4bdab39b0766f689d24475205e15c786a9e1ac7a649e995ac3c6b0f2ac6aab4c9ad33ad6d1b8912e902cd2073902d4567515cd4d8f5364d52076244da40b6b4c6e40dbb6379119ea66acc0ebd13b5216dd95d5a375885d9b39b1ac6c6b6d076b43cad0f6cc2b7611bd8567615b6c2a5ba66741d2dd13b846b30a9d9a35d995b933b3363 ++
      wordBlock 18 9 0x1d95bb406ee5adcc8db32f6d80b5bd6377696d795⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible6Modes.m3324.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨295,
      wordBlock 18 60 0xb5c42d712cd21752f2d4bd9b02e6e409b99278571e1ac79235ea64ac3dab902b8c0ae6caba46aec64cc0bb66cadad31bb6374a15d48577655e81e7a99ae246b9b3ae846d48d5b8406e201bba476101d84676201e880ad112b500af182bc64b41dad440b5402e11bb9102e500cca033285d4a036280d8c0f66886e119ba66741d1e846ccd8f5285 ++
      wordBlock 18 5 0x2b6f26f696b5adb491ad6d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible6Modes.m3324.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨297,
      wordBlock 18 60 0xb5c4ae900cd2173b64d4bc9b9026ed85bda26f6a9dd947a991eb4cac3c6b4c9ad33abda2b7652e6caba46aec64bb44b3b61d456756d1d5d336b1adad336b5c740d5d485d40d7601e6e101b8806e991d84076119d9927a101e880af192d076b511b30adcca035280d4c035302d85676688d9a2767496c2a5bba2b43c6dcd1d9d31e846b911ae4ce ++
      wordBlock 18 9 0x2b6f2b96b6e712ccbcb6acab9b59e159b5b5ad710⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible6Modes.m3324.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨301,
      wordBlock 18 60 0xb5b5ad710b5c4b3485da40f6a88dad276b4b6e649da89b5326e6caba46aec64cd2a73712ced875274d8d93648d6ed8dd28577655e81ead0aeb903b7656e6ceba11b3503ced8f66ce6e101ba6076101d84676201d9927a101e8807aa26b440ad402bc60af192d440b5402dd10b9102e500b940f3280cca175280d8a01b881ccc09e846ad40f5285 ++
      wordBlock 18 4 0x6f695e9597a56ed246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible6Modes.m3324.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨302,
      wordBlock 18 60 0x77649e959cd2175910da40f6a88dad6dbda277651e1ad7a991eba2af68ad6d1b7652e6cabb19350f1d45675881dac6b6b4c6e40dd03575215e446ae40ee01ecd40f3b63d5217568dd9b39b8406e201ba64741d9d8407a101e8807a206b440ad402bc64b43dad446b5402dd12b9102e4c9b9402e503d8565b0a96ee8adcd1cc2a7668dd9d32b503 ++
      wordBlock 18 7 0x1d9597b6b330f6d6d735b64b5e573b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible6Modes.m3324.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨304,
      wordBlock 18 60 0xd4bdb654bdaa236b596c1d9bda278571e1ac7ad32b0f2ac6aabda2b5326e902cd2a73b61d45735363d4d935481d644f6364da2176902dad31e246ad0aebd13b7656e246cd40db1ac6c6b5b8406e201b8856e981ba64741d9d8407a101e8807a206b440b41dad500b9102e4c9b9402e503d846f615b76206d074b540edd13b8469d995ad40f3363 ++
      wordBlock 18 6 0xccbdb5b59ced2f501d7491ae903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible6Modes.m3324.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨308,
      wordBlock 18 60 0xd11839020f688530315324595b1891063a4196b46b4c1ad7232368e99a3ace952065a1b989126cad9b34b3266cdd273902d4567515cd52075749d89136364da40b691a0cc0c39030ed8c58851765462461911a302b8c8ce503595217302bd58d7568dd891833641664a3cadd8567615bd8c0e5233d4c0c33631665464ce8f0ae6a1e9ab3b3363 ++
      wordBlock 18 12 0xd60746d95982b66ba4cdbda501d980bb3033d80b863038ee9032f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible6Modes.m3324.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨309,
      wordBlock 18 60 0x980b85846194023da59687b3500cdc40390214c0c544418c0863a4196b233a28e99a5a1b9765266ca9b0b7515bd953033030ed8c5d951a11868d61ab3a302b8c8ce5d959891b5235d521435ac0d6b452f214bd858d21635a32808ca163ca894a026280cca033285ccd935280d4c0b5710d8c036303d9a2033a2ccc083363948d652859ab3b3363 ++
      wordBlock 18 2 0xd607a6ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible6Modes.m3324.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨310,
      wordBlock 18 60 0x940db3480da40f6918da567695b1511055031765230a99686e5a8996b265d94989126c2dd45675274d540f5749d80776244d953035030ed8c53a515e545d951911866ce8ed8e5d9599b3b3503ce40f3b63d48d75485d5a3433a40ce9632808ca163ca894a0262809a86e6a899ab2730adcca033300d4c036280d8c0367491933a523594a175285 ++
      wordBlock 18 7 0x35959980b835000e40065001940e3c60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible6Modes.m3324.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨311,
      wordBlock 18 60 0x18c023260cd21752460cbc834c90e3583b610ee885cd117650630218e8865ad1ad3232f28ee8a3cd18f34a6b5ccdc4b3b61d45675674d5d27574cd9c4b691a1911868461a35a50359521656359807a66ced5217601e0d6b452f214bd858d21635a3280948da528098a026a89ccc035280d4c0b5710d8a036300d9d265cd1ccc0b668dd9d3064ce ++
      wordBlock 18 9 0x3581e8dbc6501d980b833000e2003900164405d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible6Modes.m3324.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨312,
      wordBlock 18 60 0xd952f6903da5676b4b0e408550318c0863a28ce8a3da28f6aa54819686e5a89980766c2dcd2a73712d52075503d644f691a0d40c354b0e40c3b630f58c58851765466ce8c0ae50359891a66cecc0af3503ce40f3b63d40d452f214bd864c919524654b8ca02523694a0252f29734a62809aa226a89cca033300d4c035302d8a0363000ce885995 ++
      wordBlock 18 9 0x2602bd6566501dd407465001940c6900cd4035636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible6Modes.m3324.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨313,
      wordBlock 18 60 0xee883da214e90550315e505959173445d941891063a41ad306b5c8cbda3a668ea263ba2949d256f19686e5a899b34b302ecc91b3712cdd27515cd49135364d52075503d5d275913d891366cad9c4835030d52c39030ed8c62461ab3a302b8c8ce3b639891b302bcd40c64c91952e6a1b9aa226a89ccd9058d1948ce5cd1d4c0f615cd9d333303 ++
      wordBlock 18 17 0x35959980b859101764865001940e54809687a5a88cd4033900d54035880d64436500da40032f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible6Modes.m3324.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨314,
      wordBlock 18 60 0x9806f3500d94003b610ee883da21656c5cd11765063a4196b065ad19d3069021ab286b5c8f68a503396a265d94989133712d40cf511bd59d35749d5d335913d80776244d9217691a0e40c53a517656302b8f58f3903d521458d28ca0232858f2a2528098a026a89cca033285ccc033364d856f6300d9d24654c973466acad9d30599594a175285 ++
      wordBlock 18 8 0xd6076602b1b653501d0d40065008c8d63c60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible6Modes.m3324.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨315,
      wordBlock 18 60 0x8f1825246cd4035636da40c384615110550316564630218e8863a4196b233a29686e5a89cdc4b6364d953367120d40c39030ed8c5d9519b3a3b6397656624699b3b3503d48d75485d891835ac0d6b458d21635a32808ca163ca8948da528094bca62809a86e6a889aa266ac9cca033285ccc033364d4a035302d5c436280d8c0033a2ccc0a5285 ++
      wordBlock 18 2 0xd65646500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible6Modes.m3324.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨316,
      wordBlock 18 60 0xcd2033500ce4035910da4036959daa2038d10ee883d610f688550315bc45959173445d94196b4674c1ad723a898ee8a3cd18f68a54819686e5a8996b265d949b34b3712cdd273b61d4567574cd62076485d9c4b6b1a0d40c39030ed8c54851911866ce8ed8e5035958d6601e9933b3503ce40f5035d52175635d5a366a889aa265cd1d9d3064ce ++
      wordBlock 18 10 0xd6566501d980bb501d0e20059101940065038d2025036⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible6Modes.m3324.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨317,
      wordBlock 18 60 0x18c0232609806f52460cbc838d60ed843ba21656c5cd117650630218e886aca1ad306b5c8cbca3ba296a273712cdd273b61d456f5674d5b475749d5d335913da46b6b4c0e40c3d6316214624619b3868d6940d65d9599b3b302bce40c52f21635a32808f2b6523694a0252f29734a62809aa266ac9cc2b73300d4c035710d8c03668897347674c ++
      wordBlock 18 11 0x3581d980ac6da51b6b2501dcc0cc33000e2003dac0f6b45300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible6Modes.m3324.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨318,
      wordBlock 18 60 0xd64436500d952f6900da56432f60e4083da214e9054c91540c63a41ad306b5c8c8da32f68e99a3a898eb3a3da2952065a1b96a26601d989126b5ccc0bb3246cd2a73902d456f515cd4d935481da46835030d52c3b63162145d95189186ace8c0ae3233940d66246cc0af50350cd90599219324654b9aa226a89d8c0e52330cd8c5995ccc0f3363 ++
      wordBlock 18 10 0xd6566501d980b865001940e54809687a6c2bcd4035236⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible6Modes.m3324.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨319,
      wordBlock 18 60 0x194025a1ecd40365000ee883da215b4457941734463a4196b46aca8e99a3da295bc65a1b96a266c2dcda27511bd456f515cd49d35749d5d3367120cc0c3b6314e945d95189186ace8c0ae3233976566246d48d754858ca02328594a025cd298a026a1b9aa273280ccc033364d4c035712d8a036300d9d24654cd9d303363948d73303ccd8f5285 ++
      wordBlock 18 3 0x2602e149186303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible6Modes.m3324.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨320,
      wordBlock 18 60 0x1940232358ce923c60cd2173500da40f695b0e4083da215530595b1765230a98f68a503395b465d9498912668dd4567515bd52075689d5b475749d9217654cda46839030f58c53a517654644619b3a302b9807a66cecc0af3903d521433640d6b465498ca023ca894a026280cca033285ccc033364d4a035300d8a036300d9d2459951933a5285 ++
      wordBlock 18 7 0x3581d1b65263a4980bb30330d4005500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible6Modes.m3324.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3324 : BetaIrreducible6Modes.m3324.Ranked models[3]! BetaPrefixes.p331 91 121 :=
  (((((ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible6Rows13
