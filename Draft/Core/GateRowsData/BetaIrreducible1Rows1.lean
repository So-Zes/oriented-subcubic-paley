module

public import Draft.Core.GateRowsData.Suffix22112
public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible1Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible1Rows1

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0xd4e935759d86b763a4d9e4832460c99834810d2a43561149d053941520454f11640c59131891068ca1a40a322e8c91a32668ea063b6196a065ad196bc66b4c9ad726c859b2366ccacc99b36a9cdd875033d444f5244d49d35681d823766cad9c085833190763d0296c0e5b13971d26d1acc11b37a2cdeab53940e68854d118d323aa9d440f671a ++
      wordBlock 18 45 0x3561ed435a6a2b0d20034f10d40035a51a52e3af18f6966dadcc3db3636cdbdb501bd5b5b614b0e1826b03cc69767aa1656c65ad8cbda5a1b9b0b7515bd82b65394969125b94971126c44cc19832360d344534c1606c642d1965469a28f3ca6300cc21731ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible1Modes.m1836.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 18 60 0x4e18138804f2b55689562015963cc21731adcce93534cd4e935759d840f61add8e90b4812d2a4bb6136c0cdb1336e50e48d39b28e7023ad31362e4d91936664dd8539024f68956d1560cd5913571115d945a409691a5b0756d4ccc0bb3246cda073702d40cf5113d4913608dd9b28b6462d998d4d136910da743a9116c85d4e535103d8217634c ++
      wordBlock 18 53 0xb4352d3c4baf1d435b52d63a8ad3c3555878b5a535b58eb033ad2d3da555b5b3036cdbdb501bd852cd6464f21569a2cc69767aa2d6b4da1b396b53c644f591581b5656d695b5b0b73300d456f5280d846f615bd8c00b5612dd84ba8136bc539aa59c0968ca5b3296d02cc198ba6439100e5953a990ebac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible1Modes.m1836.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x900ce44a892b24c51831c08cb0345919187088aa22a818b214a61e2a440cda246d314260530d61488868ae26d1254009518258b89ba4290d4a50029694c50031ea8ca3332c6d162e459d91840475712c1d52101494b84a0212d688a022af18b0762cad928ccc9a244d3224d131441186088a20961e328ad161e4b0d62c35928aca5955258e12ce ++
      wordBlock 18 42 0x26689234c91344c1134419a208d26400c8333240cc913448b912464499922408907624858923644802ae50c10351d861cca88214901e240b8a01d280d4aba4300ad101e480752035489c12d64500ad403351d26101e840ba1cd2880d6402b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible1Modes.m2808.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0x509814a2b52d8d94886b655c26070a21caa9a5b3aa6d1aa442c260458b91676461011d5c49d8528404b075482b5252d98a866e519ba4686b5a8706a201c87072201c8a87264a90f6a54029518a9182a470a93c6c11bb11c2ccca64a21a595a4b39186047531904668215a1956aaa69046b040ec5104587927594b0d59baca5442ccf252182a510 ++
      wordBlock 18 39 0x1234cb1b26c6f16a911122e4890194806a9d1c2a8712029318a8c62c30051d85a2886ae529ccaa8c412270500ad9992709c1c4a8a64629d12a83dac4c9b1b2ac6f245999906668235aa81a419a9460a7112c113b1462cd1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible1Modes.m2808.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0x8b2162c8da419a9460a7112c113b3468159505b381bac09b4427590a58c4b631368a161e85b3a26d1a5b3aa910ab1d2c26004bd8135c04eb024f11252c495b126aa121e84a0212a884b5a22808b0762cad90a0242a89286e4a33a435a9500a5462a500b046ec500b332ac86088a222ad1a411a90ceb040ec5108b0d64a2b933c824d11258ea510 ++
      wordBlock 18 48 0xad3046d191aa42b9411d842b5c0ae92c6c9b1bc6208d066a8235ca746aa870aa402c90306328234c08e5044d1115861cca882169cca08e90454912d2e101e840ba16d6872b61cd2880762035900ae403391bca911ba5b5a9918a744aa0f6a846ea270aa462ac64b03da2a81⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible1Modes.m2808.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 60 0x6620198a866e51a1a5686b5a8706a201aa89721c1c888722a1c992726aa90d6a43da9500a5462a460a91c2a4c9a93c6a500a9462c11bb11c2c500b332b12a8c4c431318c4d7320adc8c632761d052f415bd0aa343006965692ced258d904666181a08568655aaa9a411a90cea71d2c103b14432085c8a234103d058f471a66eb2ccf2c9d67134c ++
      wordBlock 18 39 0x1ab94a732b4761666499dac689c1aba4a744ac4c9b1bcb1918c8d932b59d12a34749641999a7468235a888a51829c44b044ecd1ac823726a9d044f4310d1c0994886b655caa9a5b3aa910ab1d2c260c5c6b2910d2d8d9076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible1Modes.m2808.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0xca46344a88aa062c85c823726a9d044f4310d1c08159505b381bac12d8c4da285222161e85b3b1488c5c6b1b4cca4434b6304e5013a404eb024f1095642561096b448ca126aa121e84a0222808ab262c1d90a024a1b928cf1300c8c032749c9d87414bd0aa34300c944222888ab472085c8a234103d058e2c35928af275909654496384a231288 ++
      wordBlock 18 49 0x1da20ad3246d10ae501daa0ae932b5ccad934681066a844f18435a221e892164480c54031518c64032500ca40346a9d240f49130632819a21158445a5d1d84199206d7023a411bca101e840ba14a885b5a1cad8734a203589bc642f6912a24ac9c456f14a8c5c4b1918c6d732364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible1Modes.m2808.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x461c11c44c823726a9d044f43102a440ad95530d71488c6d332910d2d8c9500258b8963626e50a43529400a51829694a5ad31400c7aa328cccb1b458b916764610127494a10128704b075482b52101494b5256f1300c4d9320adc8c032318c9d8742a8d0c00c51031e891860c82172288d040f4163258789bac458792c35c9d64a595521831288 ++
      wordBlock 18 47 0x12a44274689da2266889d92276ab2b5ccad9110664991899002a8acab132ae51104651d87476124078902e25e489918280d4aba42b694cdaa44079102e480752035489c12b61500ad403351d27115bc64432364ca46340add122344a8d1d274b4b32c0ccb13459191666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible1Modes.m2808.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0x5652d5d4c8cb5a3ad18f328b01e2e468b9a22eeb0d103380d5301e4c1193b59540ad627458d3167598c07a54a9953465cf298214b7022de48da33396b4e70239e49362e4d9993676560cd5c44575916c1d5b1116d648c8ba3a818eb265a8196b266c1d390d4e5953aeb15759560ad59638c87a32ce8f3c8e71a571d23aa9368ad6c35968ae6c35 ++
      wordBlock 18 45 0xb9923a648eda554d915b4c58d9234c98f21654c92d654d62e4f07569638d3463c1d94b3a6a332d6b4b902340ccd9033644ce9023a469302e4c9193266549115274559d9601d58911695b5ad3234818f2b652f69520656d1980766485992366a1b39694e7a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible1Modes.m2808.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0x5652de19578695e9aa7ae52b0d6ad3c53b59589d16759752a5ddacae46ae274b9bc9362e4dd255833571115d645b1116d4c5b571b0666c1d9b9926ea25da7476a25db9478235e1ad7a649eba4ac19ab0f6ad326bd12b444ed11bb53c6ec64bb32aed12bb4695a2badc69582b7a68ab4d1af4695c746c119baa978216d1034d8796c3576eb2ecf2 ++
      wordBlock 18 53 0x16b636f6556a336d656d2ce5ad6de5a5acb5956466c9d9b48974e51e5ad7a222b6d6adbdad264b9462e7024c8793c1d54d31562e5a58dd3ac4c9993b614f0b556765a56d6b4c5ad71b1ad6c919b2666d205b4a974911d27479215e48dac91ab266ad402d244b49d2d6d1b5bc6e11bb8912e6caba4695761⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible1Modes.m2808.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 18 60 0xac35abcca0ed645dac19bca301e940ae60359821666f2b840ee274b9bcae71a0cbd835490e64839aa14e5054f11552463a4196b469928c8ba3a818eb265a1b96bc66c8dac19ab0f6b444ed11bb7112dc64bb112ec64bb32aed1a0dd645bac8d87ab71a0cb3834d10d56453ac1658c65951a68a321e0e688634c8eaa6d103b71d25a2b9b0d6ecf2 ++
      wordBlock 18 46 0x95b3a562eb5bdad0ce16d2c5b94adb5ad91bb9c0ae8ca8f076528894b3ab510b94403b6115b445d941a56c6b4c8f2b6503394bda601d99216648d99b2a6a1bb5b46d903b644ee11bb9402e6caba40ae91a0cb5834f114d70555915584594b1969632d68eb46b0ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible1Modes.m2808.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span1836 : BetaIrreducible1Modes.m1836.Ranked models[3]! BetaPrefixes.p33 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1))

theorem span2808 : BetaIrreducible1Modes.m2808.Ranked models[3]! BetaPrefixes.p33 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10)))))


end Seven.GateBits.BetaIrreducible1Rows1
