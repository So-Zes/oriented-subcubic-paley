module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows7

def input0 : Chunk := ⟨121,
      wordBlock 18 60 0x124ae1b54c58bb172ad054f431004b9818d20664823a410cc044c911524458d1254e12e684bda1b9c870b61cd287652227088b9a2a1b8ab262c2d8b69642709286e4ac9936ab102ec446f1300c5b5b201dc9bc72749d1b2b46f2d1c4b4749051402963c587b171ad040c139c04eb024f10967425a5123c8494b848ba2c1dc8c63412bd04ce4a2b ++
      wordBlock 18 12 0x8738a2b648ae922d640638b234c064a019aa094c0293010ca04530⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m1116.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨122,
      wordBlock 18 60 0x61801328066a824700a1c22c8dc405b172ad044c1528062601992109c04488114204549116b4495b8489a1b5c8a88e4a89c456f1300c80772035c8d93415bd09c34712d1dc415100a1802963868ae2288930d7161ec8217230804eb0257109674494b125ce121e848ba2c9d928cf1310c4ca32761d0ca22c25c8277412bd05ce4288928af4288 ++
      wordBlock 18 9 0x31026c419b1626c59981880094221d92876aa2a64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m1116.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨123,
      wordBlock 18 60 0x66ab1153c59bb2258051a019920963425ad0a16044c91152449531256e128084a8212e686d721cd28a86e2cad90a024a1b92b264daac4a0312a0c5b5b201dc80d72280c8dd340add056f4270d1d2747710565428600a28042ce869b21bac90b3a4c35c587b165e04d70139404eb025710969449aa8b0764a33d052e22a08aa8722a0d05cf2759 ++
      wordBlock 18 8 0x92b461ce2876aa2ba4d1d4444d1c8d3018a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m1116.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨124,
      wordBlock 18 60 0x628048b08b2364a13c405b208dd002f4113d0c401468052a015280664844c984a821cad873ab102ec41bb10eec585b201dc80d720adc846f4033d1a2746b1d1b2b46f20544015950a18028a086eb2228892ba64cb5c587b171ac8a20139c093c4259d0969448ca123a849aa8485a121e8b07642a8928cf20a5c8c6343288b29642b0c82d64a2b ++
      wordBlock 18 2 0x876884913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m1116.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨125,
      wordBlock 18 60 0xc409b16268b5901860063a824588b0362c8dc444f162ec823743100634844c9113a6122686d721cd2873aa2cadc42b7115bc5b5b1712c80772260c8c032364d00af46f2d1dc41450054402860868ae2288c597b2288093c425590958448ca123a849738487a122e84aa22af18b07642a8928cf13108b0964a0bc8ac34133d0cc3473290a224a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m1116.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨140,
      wordBlock 18 53 0x3106647648962632c4f208dd002c94a825e48ab9c31220c6ca4b5914daac40bb2364d02d746b1d1b28c510461814cf2c8a20962e26e50a425290d4a51829674ca3349d852c1d5202d4833525cf12a8c4c431318c9d87432845859185849dc52858d04af4173d0ac0951026eb0cb2b4597928604b0d74288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m1116.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨141,
      wordBlock 18 60 0x2589897aa4b573166ec8963235cd0c4094a82ae90c4a83286d19104b69547715210148505256f106ec4a831300c5b5b1712c8c032364d0a00c510461814cf2d040ca41d29094a435294c0a5a5314c0c7aa328cccb334757127614a1c12c1d521a14870525cf12a8c829726a1d0aa11850461611c54471b34133d0cc0961e26eb1161e49d652860 ++
      wordBlock 18 3 0x346d1c419b1226⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m1116.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨142,
      wordBlock 18 56 0x2528097a2c419b1666312c116664b573122e252a0a50846101195b4a461495b536ab102ec456f12a0c4c031344c8c0346b1d1bc89a2b46183171ac8a23230825460962e290d4a51829694ca33459b9186847571482b520cd48685252f1298c829742a831420c70a3282d1c6cc827720b5328ad27594a1812c35d0a234308⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m1116.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨143,
      wordBlock 18 60 0x2ae30cae9c8d31182b4b037122ec4b5b16eec823494a8258d8a40d29634aba4312a0c7924610127494b5912da552103102ec4c031712c82b72300c8d93402bd02b74300d1ac49a2b314411c744a58d4cf2c8a20962e26e50a435314c0cb33458b927614a1c1482b520cd48705252f12a8c4c43276131e28ca0b4614320b5d04cc95104b0d74288 ++
      wordBlock 18 2 0xc439b16e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m1116.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨144,
      wordBlock 18 60 0x25ea92d9dc435b12d629420ab9c3122118404656d28404b0b548505250f102ec44af1300c9a274280d1a2747494b1d14cf2c82172288c8c20951826e50a41d294c0c7aa32ccd162e4b075482b521c31310c4c631328c4d732298c8c60952825858c508314a0c70a31cc8cb0b458591850c82774133d0cc3470ad1cc8951026eb0ca2b49d674288 ++
      wordBlock 18 3 0x12d4c2923746f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m1116.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨145,
      wordBlock 18 60 0xc43991cd24764b122625898c4354b57310d6c4b58963625e489b1b26e90aba431220c50031634c7923286d16d64b69547715256f1300c4d932260c89c32300c8d932374c9a274270d1a249595461811c74530d7230826e50a41d29094a43529460ca334a1c12c1d521c1494bd042cc508461612771c8277417325879165e49d6528604b0d74288 ++
      wordBlock 18 3 0xc4d1c409b1066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible4Modes.m1116.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨146,
      wordBlock 18 60 0xc5b98ab6432b2546c9c8d30ca13d044f4153d0c4094a82ae70cb1b4610127494b0b52da551d25478a5204d481b5254f102ec44af12a0c9d27474925e68a61e314411860c8214962e29074a51829695166e461a127614b075482b521a312a8c4c631354c82972318d052f42a8258589b9c314a11616d04ac9510258789bac328accb2b458792860 ++
      wordBlock 18 1 0x310e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible4Modes.m1116.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨147,
      wordBlock 18 60 0xc419b1666d1bc497aa4b573166e252a0a50829bc4aba431220c4a8316b519104a4612da5521414daac41bb115bc4a8316d6c8c032749d1c491860533cb171ac8a232308d050c951829460a53029694c53032ccd166e461a11d5c4a1c14868521c1494bc4aa3135cc9a87410b31420c70a47153209dd04cf4330254409bac49d652860c9a674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible4Modes.m1116.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨148,
      wordBlock 18 60 0x473491d922abc4c4b04b0352d5cc435b122ec4b5b16eed054c94a825400979229420a6f12aa64aba4312a0c50031e4916d64654d195b4b69549435254d495bc80d72280c8d9340b5d0c0346b1d1bc89a2b530d72085c8a234103258b89b94290d4a518328cd162e520ad4833c4a6312a8c8a6342a831420c78a3282d1d54c827720b549d674288 ++
      wordBlock 18 6 0x25e8b10e6c5b98ab8c463491992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible4Modes.m1116.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨149,
      wordBlock 18 60 0xc5b98ab642ae3346f1c8d3097aa3284f10d6c4b5b4153d0c40ab9c2ae91181b461012c2d4b695474952143102ec44af1300c9d274300d1d24c510471d1261e533c89b9429074a518294c0a5a532ccd162e49d8528704b075482b521c31310c4ca32318d052f4328d1ca8952825858c78a461411c54c8cc34133d0cc34732254409bac328accb2b ++
      wordBlock 18 3 0x118e24b63710e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible4Modes.m1116.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨150,
      wordBlock 18 55 0x3106647648962645998ab9c312212d6451dc72300c8d934270d1a24c510461814c35c82172288d050c962e29094a51831ea8ca3349d852c1d520ad48705252d4973c4c431328c4d73410bd0ca09528258589b9c314a0c70a45859185849dc7209dc9dc7412bd05cf470a254409bac328ad165e49d6528604b0d74288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible4Modes.m1116.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨151,
      wordBlock 18 60 0x51b254751d1d44962625ea916264b57310d6c4b5b166ec8963235cd054c94a829634aba431634c5ad31e48ca1b45b592da5519d9474951dc548405254d4daac407b106ec8a032364c9d274270d0a03474946181265e4a58d4c3529074a425290d4ca33459b9186849d852870520cd494bc4aa320a5d052f42a8461611d544a160961e4a1812c35 ++
      wordBlock 18 4 0x3134494a0c409b10e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible4Modes.m1116.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨152,
      wordBlock 18 55 0x31066c599b200d32c4d2c0dc8237400bd044c94a82ae70c48831b28cb1b461011d944a1014daac40bb12a0d02d746b126caca61e314411860c8a20962e26e50a41d290d4a51829694c7aa328cd166e461a12c1d5202d482b520cd4868c4aa320a5c8c63432825858ca0b4585b22b0d0ac0951025879161e4a1834288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible4Modes.m1116.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨153,
      wordBlock 18 54 0xc419896264b573208d252a0a40d31b29195b4b5914850c40bb10eec4d931712c89832364d02b74300d1ac746ca268acc510461811d744a58f228829074a425290d4c530458b927615202d482bc4aa31310c4d7342a831cc8ca0b459591850461612858c82d74133d1cc8951025878ca2b49d6528604b0d74288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible4Modes.m1116.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨196,
      wordBlock 18 60 0x36c6cdb9c396b4e6ca39e49360e4d9d93c254f591595b5765166ca5a1616c2d5b59232f68eb263b618f096527494ac25a1b9688e5d949a86e6a899ad726c159b2b4bae935440e4153aeb1386055d6558238c83a3cf298a20b6262dca8b7aa368ccdb9439675362e4dd8559735b0756c5c96ac66cca3903557715604e32268f3a8e71a571d23aa9 ++
      wordBlock 18 13 0xd61e3acad3c355597a3cb59a8acb4255a02e52162d8d8bb6135858d792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible4Modes.m1116.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨197,
      wordBlock 18 60 0x97612635c9b570b5852ed84d636396b4eba44ddc539024f0953d645595956d15614159135a06d69025a56d6d648cbda3c258f34a3da294b1a53749686e62449a9726c259b2b4bbac3544157595658e5d742de08b7aa36c4cdb3336e10e41d39c08e7823ae1136264d91936664d9b95c445b0763ac1968ce5a819b2166cc23961632c6571d23aa9 ++
      wordBlock 18 13 0x167aa5a6a8d61e2db18bac139ea8eb0359e0a326e8caa23c8594b5a5a44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible4Modes.m1116.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨199,
      wordBlock 18 60 0x8f2d66a2b2d694b6c63ac0d564694e50b636358d8e42d3a82ceba44d8d93c2d55959567655d2558405640d5d6459e296c2d5b59232368f68a52b094b1a5d94989126a0b9b2b66ce22eba4d51039655596398d30b62e2dc08b7a236c0cdb9439c09362e4dd855c445b532322e8eb063cc296b066cc239e28eb8c55d4559535755232e68f38a3aa9 ++
      wordBlock 18 3 0xd6d69ad2d3c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible4Modes.m1116.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨203,
      wordBlock 18 60 0x5a52d6d0a8eb463c8594b5a5a5497610b5852d6b4d48136c2ce48d396b4eb0b3ad30eba44e409565655b4558505644d595b5a50d695b5b19232668ca8232f68f2963da294b1a52f69ad726ca59b2b4d4d14e180b7822de88b7aa36e10e70239e0936464d999366e4dd055c44575116d445b5323a818eb065ac196b465af19b2166cc239c295943 ++
      wordBlock 18 15 0xb4f12ebc567aa5a6aa535c97570b5a52ed04e49d39e88eb03564cd5d4c575716782⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible4Modes.m1116.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨204,
      wordBlock 18 60 0x2d694bb413ac0e3c8594b5a539496d125d442d8d8d63636c6ce4853ac2ceba44d8d937514f0b556365656d678a5a50d695b5b0b632f694ac252f69a82e6cd29b38a6cea2eba4d4d15658e32ce8f3ca5cf298d30b62e2dc08b7a236c0cdb9439c09362e4dd053761575116d445b532322e96a066c0d39e28eb8c55d4559435654e32e68eb863ce2 ++
      wordBlock 18 6 0x94d725d5c55b593c358f0d66a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible4Modes.m1116.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨206,
      wordBlock 18 60 0x97510b5ad2d8d8bb6135858d63635e48e48539234e5ad3ac2ceb4c4d9d939024f0953c644f5913daa55859581b5765167495a16169435b0b632368ca023b61949d25a1b96a265d9498d126a1b9a9726c2535440e5953aeb1386055d66634c36c0cdb944d8b937414dd855833575116c5c5b5116d4c8ea065a339b214e70a5604e322639c695c74 ++
      wordBlock 18 11 0x23b715597a3c359a8acbb413ac0d39aa5a52e3c859485a5b44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible4Modes.m1116.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨210,
      wordBlock 18 60 0x4ddc53c254f591561655bc5581b575915d9459b2968585b0556c2d5b591b0766c6b5b9926ed85d91376649da5c76991da8976e71e0ad786b5e91a7aa26b0f6ad326bc64af44ad076b446ed4c9b744add94b9236ec64bb44aed2a5608d671a6e181ebacaf3c93626565cd6c0d5b075b066769d1db94b444eecca5604de19d7a66ab0eead3a5baa9 ++
      wordBlock 18 20 0x7a02eb425ad2c556c97646ee1adb92b6e5ad4f0d5565eb965537aa5a02dbab17a221e9aaad3c6d4b1b8035360e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible4Modes.m1116.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨211,
      wordBlock 18 60 0x7a6aadd845606d681b5a3096c256c1d9bb6176141da5c782b5e1ad7a161e9027ae92b0f6ad206bd12af6aad481b8076ec64bb1b2ed1259d65b8a074119e9a27aeb2b4d1af4cad0c6b861536264d91936664d9b9583376911da54769d2b066b444ed4f1b7112ecc257151b06e6ea85e982ad306d1336c119b9a26eaa5e08578616b0c6b440ed4d1 ++
      wordBlock 18 5 0x16dadb96b6ecadbb6b55d5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible4Modes.m1116.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨212,
      wordBlock 18 60 0x57571bab16ed05d833b52c6e10b4d8d93daa55bc557495656d66ca7640dda9976e91e1ad7a261e9027a469eb4c7ad72b0f6ad1a2bda2b43dad11bb5206d4c9b9036e4c9b9616ecea59c69b1857450de9a2b861536464d999366e560cd5d445b035b06676ac5db84ac19adc44bb42aed1a6ea85e09d7a60ab4e96e689baa978215e185ac11ad103 ++
      wordBlock 18 7 0x2b4b1b546156c976c6eb58555919580b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible4Modes.m1116.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨213,
      wordBlock 18 60 0x4f0d5564659c096d026eac5e888b8636ec8d4d9d93da255959590359e2968405a3096c2d5b551b0ad6ed85d913782b5e9027a649eba4ad2a6bd12b5402e58dbb15138e274119e9a2af4cad0c6b840d362e4d91937615b531da4476951db9478235e18d7a912b0e6ad386d113bb30aecca55d45595357552b4c1ad3a6d133b7151b0466e68ad4d1 ++
      wordBlock 18 1 0x2b4b1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible4Modes.m1116.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨214,
      wordBlock 18 60 0x5a30969435b0b5b0766c6b5b992741d9d81376201d903786b5e8807a261e9027a469e9927aa25ea997ad32b02eac3dab481ad4a2bd12b43dad11bb5206e19db9421671a7aeb2b4d1af3cabd32b431ad510b840d362e4d9193741575116c1d5b5116d4c6e6a9ba8176911da7476e51e08db7112ed0abb4695813ad306dc54571d1b046ac31ad4d1 ++
      wordBlock 18 10 0x5a52d6d0a6ed05d870ad3c6e10b4d95936765606d595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible4Modes.m1116.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1116 : BetaIrreducible4Modes.m1116.Ranked models[3]! BetaPrefixes.p331 49 79 :=
  (((((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible4Rows7
