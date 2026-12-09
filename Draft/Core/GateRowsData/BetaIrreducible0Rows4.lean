module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible0Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible0Rows4

def input0 : Chunk := ⟨320,
      wordBlock 18 60 0x1644c5d941923632808caa23cad940ce528097652601d9823662449923666cacc91b3266ccaa33481cd8bb5033d644f615bd89136280d8c036689da468391a19bca301e8f076522e94eb25dac980d666f2ce46b6035d9bc834c90d3c435490e64854c91552455611656c65a5196b46992cdd27514bd4d935749153c6322e9b0766c85cdaa453ac ++
      wordBlock 18 17 0x3d9595b3b56ce8c91256f6d5bdb582b1b65653a498e9263accd8db69120c91834810d6b43daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible0Modes.m3510.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨321,
      wordBlock 18 60 0x98e526ba40c998524414bd866ca1ad72302e8daa65244992366a1bcd8bb3b61d640f5913d856f63000ed66502b952a66035990d666f29a9d3301ecc87b3318d80d766f20cb5832f60d32434f10e3c8399214d70536415324554918e5063a4196b632f6cda273712cdd27514bd456f5163d4d73574914e525a33cda0736a9d823767021a3ca321e ++
      wordBlock 18 8 0xda0ce339495b3b56ce1ad6c3318958ba5ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible0Modes.m3510.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨336,
      wordBlock 18 60 0x3ac6ceb5c3b07530664c99939aa4ed855274559d9635c5a56f3066cc2b73266ced8756f1d856f6689d9b28b01e2e468d62e35aa4d82b39bc8ea334c8793c1d4f571562e580d5627459bcb3b59d80d76274d9bc8b6363686cdb1b36e90e7aa3ae9136764dd2557495656f511bd452f5749d82b4b62e368cf36a9d444f608dd8d70e435560af56a9 ++
      wordBlock 18 18 0xd91c0b19535b393d95d5b38bc1d2da2553645a64969aa5b3496d12cc35b61632d6b4bb6135bc4dd94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible0Modes.m3510.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨337,
      wordBlock 18 60 0x36bc4ea1b3ac6d30664c9993c2d4f6a95244559d956d15610158705640d591358075624458d733066cc8bb3246cc99b34a9cd5875244d49d356f1d846f615bd8c00b01e2ed64d4a9376b0e03539bc8ea3359bc968f2ced6752a8d52a766f236c6cdba439694e71239e48eba44d9d95d645b1916d64cdc4b511bd9c48da334d9195c44cda076702 ++
      wordBlock 18 18 0xd9180bdadd591b5676d5bd953645a64b6264d92b4b4812d6b4b6812f688bdaa358d8d6813640cd913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible0Modes.m3510.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨338,
      wordBlock 18 60 0xd6d70b5ad2ea04bda2353c4d63636a04ea1b3ac6ceb5c4c91932664dea93da2540cd5244559d9624459d2568ca5a52d695b5b40b30adcc99b3481cd5873a81d6c0f6485d9a2769022d074b91a352a4d62e35aa4d7aa39bc9391a4ed65502b576b33b59d80d766f236c6ce5a54d9d9594b571915d64d452f5749d82b4b62e36c0d362ed823756a9 ++
      wordBlock 18 12 0x4f6b734a8d59db35182ea24da893b69553645b6973676d652f5a89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible0Modes.m3510.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨339,
      wordBlock 18 60 0x2e408d4f135a04d83339234eb4c4e4093da255919567659b296902cc0bb30adced875280d640f614bdad30d4a9358b8d6a9540ad562e589d168335a3cb6035d89d0e79239e88e7aa3ae50eba44d9d9374955d255761575315d645b5933689cdc4b514bd5d275761d82b767122d8b8b7a22dea8db944d9193666cda073761d82376702390d756a9 ++
      wordBlock 18 15 0x13d953ad2f52f6d591b5676d5bd8bad159e8967aa5b69732d6cd9db3a892d6b4b681⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible0Modes.m3510.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨340,
      wordBlock 18 60 0x360ccd91336a04dd9439214e48d39460eb033b075302e4e6a95244549d15d945a32969025a56d6b4ccc0bb30adcea0756d1d644f5b03d846f615bd8913648ddad336b5c2d074b91a2f468d02b376b0e6f24c0793d1a576b1627459bcb301ece46b66f22d8d8db1b4d9d9594bcdc4b511bd9c48db034d9195833cda073702d444f5681d9c09582b ++
      wordBlock 18 19 0xbdad4f6b55394d591b6918dac0cb4c92db58ba893b654edad4db593d12cd22736d6cea24b9aa2ea04bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible0Modes.m3510.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨341,
      wordBlock 18 60 0x4c1993840549d15a44569d1681b5a56d6ccacd2073666cea073b61d52075903d6a07611bd856f6485d923766cada408b41d2d460e0353a8cd301e4c8793b59580d562745a9d33559d80d762742dc48b79236e90e71239e48e7a23ae50eba44dd25574955d85594b571915d4c5b1933689cdc4b515bd458f5689d5d24da3336c0d36664dd873761 ++
      wordBlock 18 19 0xd6ced599b56ce2f6975076d9204bad14c9d967a2cc1db32f6d6d3361632d204ba81340ccda813ac0ceb5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible0Modes.m3510.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨342,
      wordBlock 18 60 0x3a468ec1d3b469322e4c91939aa4f111524458911695b5b32b302ecc2b73246cc99b3481cd99b3b61d49135913d8077611bd921766cada468b01e2e468d4a9360acddac4c07b301ed52a4b7122de48dba4390b4e5a539e88eb9455d2557615606d595b575315d5c5b5933689cdc4b511bd456f5749d82b7671236e5136664dd856d4ccdd875113 ++
      wordBlock 18 19 0xd6ce3ad8f56cedad8cbdadd5b58bc1d2eb44da893b6b567a25a6496da5cc35b36d2d6d30b4812d6b4bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible0Modes.m3510.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨343,
      wordBlock 18 60 0x2f688d63635b44d91339234ea1b3ad3132664f0b53da24f6a95244559d956d15644d68ca5a56f322ecc99b3300cd2a73561cea075274d4c435b03d8c03648dda46b6b5c2d074bb59352a4ddac4e4695dac589d166f25a0cf3b59d52a766f22d8d8b79236c6ce5a539e4936765652d5c64575933712d9c48db0339c093646560cd5c44cda076702 ++
      wordBlock 18 17 0xbdad4f6b75646d59d8b6d62ea24da893b694edad54d9163645a6496da5cd2273676d92b4ba81⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible0Modes.m3510.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨344,
      wordBlock 18 60 0x3ac0ceb5c4f68950335a52f30adcd2073902cea073b61d640f5a81d6c4f614bd921766cada40b691a2d074b91a358b9391a4ed65502b558b9603559bcb3b592dc48da1b36c6ce79239e88e7aa3ae50eba44d9d9374955d2557615652d595b575316c64cda273712cdd27514bd5a275749d82b4b62e2de88b7aa36c0cdb944d99b608d390d756a9 ++
      wordBlock 18 8 0xd59d936d659e8967aa5b65336d62d6b4ba81⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible0Modes.m3510.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨345,
      wordBlock 18 60 0x2e6a8d6813640ce9023b0753da25591956765a56f30adcc91b3666ced875274d846f615bd9b2b691adad30b01e2e468d02b360acddac4c079627459bc968335a1c168f2cc078e79239e88eb944d8d9367655d255761571915d4ccda273712d446f515bd82b767122dc08b7a236c4cdb9439c0936464d9993761560cf3681d444f5681d9c09582b ++
      wordBlock 18 10 0x2f6b53dadd5918e8332eb4567a25b69736f62c0b8b681⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible0Modes.m3510.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨346,
      wordBlock 18 60 0x35204d91336a04daf137650e91a3ac0ceb4c3b07530664c99939aa540cd527457651635c5a32969025a52d695bcc0bb3066cc2b73266cd2073a81ced875274d52075903d6c0f611bd9217648dda40b691adad30b41d2e468d02b376b0e0353a8cd301e4c8793d5c576b16035589d0dba43ae91594b5656f511bd456f60ad368ccdb03d444d582b ++
      wordBlock 18 20 0x4f654bdadd9204bc1d5a8cce9aa4c9d93cd24f449535c54d9332f6cd2275264d52275549d858cb02e2ed84bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible0Modes.m3510.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨347,
      wordBlock 18 60 0x2f6a8d0333ac6ceb5c4c19932464f0b53da24f6a9503354911527458075635ccc91b3481cd2a73666ced875244d6c4f611bd856f6300d9214b01e376b0e0353a8cd301e576b16035589d33b59d52a762742dc48da1b36c6cdba4390b4e5a539c48e7a23ae50eba44dd255761575333689cdc4b511bd5a275761d9c48b7a2368ccdb134d99b3761 ++
      wordBlock 18 17 0xbd9535b3b56ce2f6b7507636d30edad4c9d9679259e8b3276d6d336163d92b4b4812d2a4b5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible0Modes.m3510.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨348,
      wordBlock 18 60 0xcc358b4812d6b4b9aa2f688d6363644cdd943a468ed1a4c91932664e6a95244559d962445a56f30adcc91b3266cd2073561d5bc75913d92176689d9d27691a2c078b91a2f468d62e35aa4d82b4f075603559bcb301ed80d766f239694e7aa4d9d9374955d25581b575916c64cda27511bd452f515bd82b763642d8b9362e571135113d823756a9 ++
      wordBlock 18 12 0x35b393d954f6b4bc1d2f648e9923b654eda554d9169925b4496d95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible0Modes.m3510.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨349,
      wordBlock 18 60 0x36bc4e6ca3a408ea1b3ac6d30664c99937aa4ed855646559d956d156101587058d7166ca5ad7330adcc91b3266ced875244d49d35702d856cb01e2ed64d4a9358b8d6a93a8cd301e589d166f25a3cb3b59d89d366f236e90e42d39e48eba44d9d95749cda273712cdd27514bd456f60add9c48b62e368cce7024d91b3681cdc0b608dd9c0b56a9 ++
      wordBlock 18 14 0xd591b56762da25536459ea96992d499362642d6b4b6812e408d6363640cd913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible0Modes.m3510.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x311c118a85222148a8532b6131084c621b1b8744a23182540096d626d70a42d29400a5ad2ad64c488312a0c50031b28c6f23286ccb1b32d2d1676461011918476b126f14a10146f25256e128084bda1d94889c222808ad662cad90a024daa31181188888c4094402522096ce31100cb6345b3918804a20129104b65623008b656426090c024b63 ++
      wordBlock 18 48 0x31b451da28ad30aa742ae5146a951d861cca87468c6c931bc4cb13459991d92476aa2b5c8ad922c8d25181288890c4095182ae91162e4606d287051d25482b520ce1cd2888da2c1d90aa24a3329214a48d2ad2548d25240d49135246e12468499a1a6487690a460291c0a676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible0Modes.m2052.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0x458d9167645b591910464611d94476b126f149d252da551b2946f264079902e661019880664619b5c66e91a01d680d5a0ad686b5a8406a461ab59700adc03372101c88072649cb4ba407a902ea43da9440a52a29500a7652a01da80d6a4c9a9402c02bb00cec11bb12a2c500b344acdaa46222c16345b3926894a20129104b6554da26a442ad95 ++
      wordBlock 18 60 0x4768946d172c4e9da2ab235466651aa5476172bc51666476a946f164199ab64a419998ca4a2212c854b23527614a1c198a86a1c1aba4a734aa470b11c2c4c95240949035244d491a66401c9027240dc9137286e9480a7692a485a9236a5adb120118a851a2548a8532b598d26abc5c0f672329c8f272b2690cea456ea559a9586ad64b052ec460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible0Modes.m2052.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 18 60 0x907424350a06c4236120ae131886c6e1d1288c6290cea7572a15ba9566c14b04d901918089802270096b44270112a0495b1264a12f68765222708b0b62da590a024a1ba40ba9440a71929d94a76b2a01da80d6a500b00aec11bb1102c4a8b14022310a7532c16305220291010982130086d322d9590982430092c6e4b639368a9488ab656cda2 ++
      wordBlock 18 54 0x92bc61da28ad329da2ab23423948732a1d1aa732aa0d6876aa2b5c8ae929daab044ec4ad90c424b0392c4c19921232a2c1d90bda4a33a54629cd2a81daa470b132412660610018800640024850923424a90a10028800a40048401220049031244e12468499a1276889029480a9216a48da92b4121e050b4181b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible0Modes.m2052.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 18 60 0xd1ea9901e640b9984066201991866d71a035686b5a8406a201aa89700adc03372101c8807264a901ea51029500a71929daca8076a035a9102a4c9a9402c02bb00cec440b1222c500b334b101ec40bb1280c4c031364c80772035c89832280c8c0326f1c9d27402bd09c34280d0c0347126433ac163c8655a91072d8e9488ab656cda2c5b3b4260 ++
      wordBlock 18 43 0x1ab4c72c4e9da2ab2371666d1b45a870722a29518a91c31318d0aa347497244dca1b72d6ea485a9236ac2dab6b6c01bb12031246c499b1636c5bd9988866349a19572329c8f272b2690cea9566ad64b118311adc4eb31792c86972310d058f41ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible0Modes.m2052.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 18 60 0xc8900121e048b8142d0606c241d090d44236110b4482b8744a23188ab462b1bc5e4b21a5c8c434163d1ea81918089c02549096b444a81234a12f6889c22a898ad662c2d8b2b62da592d2e4cd2c407b102ec4a032035c82b72270c8a032689d00af4033d046f4280d1c4b219505220291010982130086d322d9590982430092c6e4b63c5b3b4260 ++
      wordBlock 18 54 0x8a9124ad1066aa4af18768a2b4cc599b46d10632a1c8d8732a1d1ac452f17aad1d842470876aa2b5c8b2362d64c8237467690c424b030656c44c912328494b8b0764ac9c42b71318d1a2747490499818400640024850923428400a20048401240e12448491a1266849d21c64876922240c49931266c4bdb1676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible0Modes.m2052.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 18 60 0xc8c4323a4d058f41add1ea8950025b589b5c296b4ab592ad84c48831400c6f231c48ca1b32c6d1840464611d9449bc528404a4612c2d4b69546f25206d4840c407b102ec4a031300c4d93201dc80d72260c8a032300d00af4033d046f4280d0c0346cad1bcb4712311811888c8654948825b389a6429100a6d132d8d16ce462012880c5b3b4260 ++
      wordBlock 18 55 0x12d4c31b451da2d1b44aa742ae5146a951d84ab5c459991cd24764b208dd044f46f1c8e5094604a2212c8d25460a4352ae91181b4656d28704b075482b530b7115bc4c632364d0aa3474929214aa892ab2549035244d4cd2c491b1266c49db12f6c89034240291c0a6762a990c470462a14689522a14cadc46b71394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible0Modes.m2052.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 18 60 0x4f2b56c855b2365b0396c4e6b1b9b408b4812d2a4b7122de48bb6135204d6d135bc4da1b390b4e48d396b4e6ca39e48eb4c4d9d937494e4093daa55b4557495644d595b571915d945a4696c645b59232668cbda3a898f34a3da2949d25a899ad726cad9b348ea7455aa63d1a2ed64da6439bc8ea644da255689576b166f28ed663d12976b26d12 ++
      wordBlock 18 60 0x35b38eb634f65556ce8f6566b632d074b460358b8d6463a8cd3c1d4f215562e5a0cd68888f076522e94c426a339ac0cd6f639e88b5ad39c08eb1b559d9583357111695b8c8ba3c2d94bda5af19b074b6ce2db58bac936d30e4ad4db59591b5a6496d955b6956dad8c9da5b4c96d725b64975926d959b694b646359d8da44390d536814daa53880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible0Modes.m2052.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

theorem span3510 : BetaIrreducible0Modes.m3510.Ranked models[3]! BetaPrefixes.p331 120 136 :=
  (((((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)))))

theorem span2052 : BetaIrreducible0Modes.m2052.Ranked models[3]! BetaPrefixes.p33 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input22 (by decide +kernel) h22))))


end Seven.GateBits.BetaIrreducible0Rows4
