module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows38

def input0 : Chunk := ⟨145,
      wordBlock 18 60 0x330d5135cc497b4b7325b58991827650a0352a88caa992ae90ada5300cd16d6480d522604b695427051e294b4bc417b16d6c64632035c846f2260c8dd32b61d12234689d2c2f4b4b25c68ac35530d7165e29074a425290d4a5a5328cd48705252d4973c4d53276131420c78a32c2d18584a1612c25c82774173d1c28961e45879165e4a1834288 ++
      wordBlock 18 4 0xc918324704ad93448d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m3060.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨146,
      wordBlock 18 60 0x51ea9498a526ab10d6c4b5b166ec92972518d1aa499102b694c12b31635101e441b919534807522604ad852da551d254b4b534ab111bc846f2918caa874528d1b2b4b4b298794a2bc5443171aca2834b2b29460a5a531ea9166e461a127614b07548685252f12a8c4c6320a5c9a87414bd0ca3472a258589b9c458591d54d04ac961e26eb0ca2b ++
      wordBlock 18 7 0x9d9a276491d92d12b5179a44d514268⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m3060.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨147,
      wordBlock 18 60 0x5342b1113c49b89910264609dac2aa64aaa12ad64ada5316b4cdaa441b919104656d1b5c489812270499d92da5509c14676c456f14a8c595b16d6c64431b5cc9bc72b59d12a346f2d2d2ca699334c91a6c533cb1510c5c68a518294c0a5a531ea9166e521a148705252f1310c82972298d042f414b31c28c73232c2f413326eb127594a1832699 ++
      wordBlock 18 5 0xcc8d4456ca6a1524cd49aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m3060.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨148,
      wordBlock 18 60 0x526294d8a26460a6b12aa64aba42b694c033318d916d64654d195b46d71295b4ad652da551d25478ac42b7115bc52a316d6c64632035d02b740b5d12a34508d1a2746f2268aca6992b0d52963528af171a25460962e26e50a43529695162e47571482b520cf12a8c4c632298d042f42a831e28ca0b32c2f209dc82d726b1d1c28ca2b49d674288 ++
      wordBlock 18 6 0x45e49199248d90ccf244d51135c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m3060.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨149,
      wordBlock 18 60 0xc99db2b64286951354524cd49aa2b69519534807522704b695467651d25478a534a94daac446f112bc54a31656c5b5b211bc9bc72918cad874528d1b2b46f229878cd324a58d2c74533cb1510c5c68962e26e50a51829674a5a531ea9162e49d852870520af1310c4c63414bd0ca0961626e71165646143412bd04cf473225440961e328accb2b ++
      wordBlock 18 3 0x9d9a44e709d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m3060.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨150,
      wordBlock 18 53 0xcc35526ab11132aa64c5ad489812270509c14676536ab1910cad874528d1a24a6992b0d52d74c5443165e26e50a425290d4c7aa458b927614a1c1482b521c1494bc4c431318c4ca3410bd052c961626e70c50832c2d27714b097209dc9dc7412bd05cf470a25440961e26eb0ca2b32cad165e49d652860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m3060.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨151,
      wordBlock 18 60 0xc59bb24a5cadc746a926d709dac2a86cc033312a0c58d318d8cb4b336a9106e480d52260489c1463651e294b4b536ab105ec41bb16d6c80d72270c8d932374cad672b61d02b744a8d2d2c959529878ac35499792963c597b28a029074a425328cd166e4a1c14833521a148705252d4973c829726a131e292c25d05cc961e26eb1161e459792c35 ++
      wordBlock 18 6 0xc91632470330d7265e526ab126e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m3060.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨152,
      wordBlock 18 60 0x44e51139c46669226645e69126e4999947aac92d7408d28674a6f1336a9106e476512da55282d4d2a536ab111bc846f2aa1d12234528d1a2746cad1bc89b2b29878ac35533cb1510c5c6b4b2b29460a59d29694ca33459b9480b520cd4868c4c431318c4ca320a5c9a87472a258589b9c3282d1616471b320b5c8a8322b025878ca2b32cad2860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m3060.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨153,
      wordBlock 18 59 0x1135cd1aa4a6b12b094c6364656d2260489c12b61505cd4270519db10eec52a31656c5b5b2364cad672b61d02b74488d12a346ca268acac35334c92d74528af1510c5978a41d29094c53032ccd162e47571480b520ad4973c4c4342a83282d165646141185849dc52c25c82d72330c9ac74133d1cc8951025878ca2b4587927594a1812c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m3060.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨196,
      wordBlock 18 60 0x4c8b9635c5a02e641d2d2a4b5ad340ccd7923604ce19d39b28e99a4f3a93d64545cd537455859567658075691a5a66a30ee8d3a63cad949d252b094dd2640d992366a1b9a9726ac92eaa4bae935441386059c69679a971d25d742d898b62e3684cda3336c4d36264d8b958335b0356c1d9684e6c0d9b074e40d3ae7232268f3a8e79a575d23ae9 ++
      wordBlock 18 1 0xd833⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m3060.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨197,
      wordBlock 18 60 0x2e608baa135b44e5003a608ea1b4c8993b614f0955374558d959035644d601d5a409695b5a60a34a98d3063ca5948da54c1980766244992166a5c9ad70b9a22eaa4bbac3440ce1854e68967598c31a54d1971d25d742d898b7822dea8da3336c0cdb1336e10e41d3ae1136264d919366e565ce5ac196b465af19b0766c859b308e585571523226 ++
      wordBlock 18 3 0x1530058d716702⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m3060.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨199,
      wordBlock 18 57 0x15300352c4d8333a629322e2d2a4d7923a408ea0b4c0b9563659b2969028c0ba34e98f2b652b094bda56f197652640d9a82cb9a22eaa4bae935440d5514c11939a258d3254d1971d2634c2d8b8b7022de88da3336c0cdb9439c09362e4dd855833571116c0d968ce5ac196b466c0d9b308e58d39e28eb8c55d4559538cb1a32e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m3060.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨203,
      wordBlock 18 60 0x564ce326e99274b5ad2e608baa135bc4e48d3a608eb1b4c1b93daa54d1156765644d634459c29691a5a56e32668d3063cad8f68a52f6953065c5498276624498e126b5c2e688baa93440cd4d138615304658d31671a8c31a54d1971d0b7022de88b7aa36c0cdb3339e0936464d999366e571116d445b5723cc296b065af19b2166c8d396155943 ++
      wordBlock 18 1 0xe49d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m3060.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨204,
      wordBlock 18 58 0x3a260d8333a62a52d62d2a4d48139214ea0b4f0b5563658d1166ca59c29695b5ad7230ee8d3a63c2d94bda534495bc6640d9a82cb9a22eaa4bae93534538e24e689514358d31671a95346634c2d8b8b7a2368ccdb0336e50e7024d8b937414dd855741560cd5d445b5725a8196b466c0d9b274e58d3ae3159438cb9a3ce28f3a8e71a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m3060.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨206,
      wordBlock 18 60 0x2e6aa521698972641d9b170b4812d6b4d81339214e48d3a668eb0b3ad313c2d55859601d5a161691a5a66a3c2d949d2534494dd25d94992166a1b9a970bbac3440cd51058d316759971d25d749821662882d898b62e2dc08b72a3684cda3336c0d36264d8b9374155d0558335b0756d448c8ba5a1396a066c1d9b214eb9c55dc559438c8995c74 ++
      wordBlock 18 4 0x951c0e8808d0b63c64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m3060.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨210,
      wordBlock 18 60 0x76dcde59dad182b666adcaad4b1ba32aec8d4c9993b6154dd156165a971b1ad6c999bb61741d9d2747604dd99279235e858ac99ab528b41dad0f6b49d2d6f1b7652e01db846ee40db9236e6caba469386059c69b8606eeb2d510b9c6936264d8b958335b0356c1d5b171b9aa76e51e08dac19ad113bb46958137a669ea5cad3a55c74575d2dc74 ++
      wordBlock 18 6 0x6d6b5eb5b4eba55a13568cdd973⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m3060.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨211,
      wordBlock 18 60 0x59b096cc2765cddb73adc0ae70255b4559135a161695b5a609b4a978075e5857a161e902ac99ab468ad2a6b500b49d2d903b644ee01dba40939a259d66d510b840d36264d919366e560cd5c445b0756c445b571b9aa76951da7476e11ea44ac19abd02b53c6ec44bb172ecc26c1b9e9827a972b06ead306d133571d15d746c119b9a26eaa6d103 ++
      wordBlock 18 2 0xb5cc9d450⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m3060.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨212,
      wordBlock 18 60 0x7ad6ed2f64eba55a33569116a445b469db43adc093cea55bc566ca74e11e5857a101e8987a469eb4cad2a6b500af68ad244b5bc6d903b8276e11bb9036e4c9b9402e508b9c29386058d31671a6e281bbacb411ae185b9c69362e4d91936664dd055741560cd6c0d5b531b06678236b066bb112ed0abb469b06e6e609e9826c119b9a278616b046 ++
      wordBlock 18 3 0x16a0b6d6b5e95b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m3060.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨213,
      wordBlock 18 60 0xadaa6d7324eba5d551568cd6a445b30ab702b9c0aec8d4c9193ce255bc566ca5a409b0ad6c919d95379635e8407a40ab4a9ad402d274b5402d903b923538e258d31d10378e32e1034d8b936464dd8558335b035da4476951da7476ac5e18d7a629ea44ac39ab4e1b444eecc255d455c5457551eb8cac3bab4e9b44cd5c746c119b9a2ac11ad4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m3060.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨214,
      wordBlock 18 60 0x7514166c25a9116cc276d0de59dadc093c2d55b4556f159c29681b6c919bdaa741d9d8507650dd99279235e8987ad32b528b43dad274b640ee11bb9102e500b9422e70aba469634c7440ed0c6b5442e103b9c69362e4d9193741575116c1d5b111b9aa6ea05da5478236ec44bb46958135650d5c5478675e99a7ae72d133b71515c746c11ab046 ++
      wordBlock 18 3 0x1b5416d6b5eb5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m3060.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨215,
      wordBlock 18 60 0xad99ab702bb2353c254f38956d159b2968585a971d9437654dd99279235e58d7a161e8807a261e91aad402d033b41dad274b5206d903b7652e09db9326e500b9422e58dba46938e24e689671a6e181d10378e32e103b9c6936664dd055741560cd6c1d5b1716d446c199ba81769d1da8176e51e18d7a62ab066ac399ea5c571d1b9a2b5346dc74 ++
      wordBlock 18 8 0x4eb8556d65a86eb085568cddb4476d4ddb73⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m3060.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨216,
      wordBlock 18 58 0x6d6b55a135b32ab6664f38956d159b29678a5a101e58579635e8407a201e91aad2a6b528b5206d913b846ee6ca4e38939a258d31671a6e281d046b411ad510b8216e71a4d8b936464d9993761571116c1d5b1116d4c6c199da4476e11db9478635e98aac19ab0e6ad386dc44bb112ed1a55d455d546e609e99a7ae32b06eaf4a9b9a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m3060.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨217,
      wordBlock 18 60 0x59b096a445b309d87076d0eb70255b45591379615e8407ad32b266ad2a6b500af6aad903b644ee500b9422e70aba46938604e689634c59c69b8a0b5442e1034d91936664d9b95c44575116d4c6e6a9da7476a05e08d7a912b066b444ed4f1bb112ecc2bb4695c546c1b9b9826ea85e09d7a60ad133b71515c746c119b9a26eaa6b046ac31ad4d1 ++
      wordBlock 18 3 0x15ad17a56deb5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m3060.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨218,
      wordBlock 18 60 0xac21536e64e3a95a3376d11db53adc0aec8d4f0b53ce24f3a9563655b4566ca5a56dd0337640dd9437654ddd9479635e8987a46ab2e6ad2a6b500b43dad481b640ee09db846ee4c9b9422e58d4e38939a259c69b0857440dd14378e32e103b9c69362e4dd055741560cd6c0d5b5116d5c6ea05da8176e51e98aaf40aed02ac3bab4e96e68ad103 ++
      wordBlock 18 8 0x56b46b6a94eb85b5417a56deb4b4eba5d551⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m3060.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨219,
      wordBlock 18 57 0x2d656755456cc276d4d3c2d4f38956d155bc566ca5a06db1ad7644dd95379635e8407a46ab528b640ee11bb940138e24e689671a7440de38cb431ad510b840ee71a4d8b936464dd855c445b0756c445b531da44769d1db9478635e98a7a912b0e6ad386bd02bb112ecc2bb32aed1a55d45eb8cad306d133b71515c746e68ab046⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m3060.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨220,
      wordBlock 18 60 0x5684d5a33569d1db4376dcde59dad182b702b90753c2d4f19152745585956765a1616a5c6c6b5bb61745cdd94376649e48d7a261e91a7aa25eb4cac0bab266ad4a2bc64b41dad274b5402d913b8076e09db9422e70aba469634c59e69b0856e181d1037450ed510b840ee71a4d899362e4dd0558335b075ba8176e51e08dbb409e99a571d2d103 ++
      wordBlock 18 2 0x4e991e943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m3060.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨221,
      wordBlock 18 60 0xb5a056a1bb59d95a33ad286b6664f389563655b4566ca5a06d68585a971d88079615e58d7a101e858ac99ab468ad2a6d076b49d2d481b9636e6ca4e389b8a078e32d046b8216e1854d91936664d9b95973571116c1d5b1116d4c6e6a9da44769d1e18d7a629ea44ac39ab4e1b7112ec4455d455d546e60ab06eaf389b0466e689baa9b5346dc74 ++
      wordBlock 18 1 0x2b6a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m3060.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨222,
      wordBlock 18 59 0x1b4606d1a15a13568cd5a4479676b6664f1913cea558d956f158911dd9479615e840ad2a6b528b4912d481b644ee11bb9036e485b9236e4c9b9616e6caba46939a259c69b1856e281bbac7411ad046b5442e085b8616e71a4d9193666560cd6c0d5b0756c446c199dab176e11db94ac19ad4f1bb112ed1a6c1b9e9827ae72b06e6c119b9a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m3060.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨223,
      wordBlock 18 60 0x5b309d4b1765cddb73adc0956f15644d66ca5a1616a5c6e101bb61749d1d84078075e48d7a101e8587a409ea89acb1ab4a9ad402d500b644ee01db9236e5004e18167596e181d046b431ad510b840d36264d8b936464d9995833571116c0d5b0756c4476911da5476ac6b066b444eec44bb172eccaaf3aad133571d15d746c119baa9ac11ad103 ++
      wordBlock 18 5 0x1b56179102d73275141680b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m3060.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨238,
      wordBlock 18 60 0x16e5236268dbba5b7498236b666ae3aae41dba32aec0dbb07432661644c648d1ae7230ee8ed863c258f2b6503394ac2537495bc6601d99b2a6a1bac99ab528b40ced274b644ee01db846ee19db9036e48db93243ae919e6a5d7498a22d5100cbb8356114e505571165cc639c196765a33ac19ad113bb32aed1a0d3a4699a8f3aab4e98eaa6dc74 ++
      wordBlock 18 10 0x1ac6e615b0d4a069188cd9251739ad6ee858ae1805af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m3060.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3060 : BetaIrreducible3Modes.m3060.Ranked models[3]! BetaPrefixes.p331 59 89 :=
  (((((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows38
