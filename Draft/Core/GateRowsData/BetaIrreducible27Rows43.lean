module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible27Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible27Rows43

def input0 : Chunk := ⟨349,
      wordBlock 18 60 0x390b4e48539234e4cd39b28e70a39c48ea0c3a864ea1b4d8d9374e4e1193c2d4f1913d645606d58535654d595b571515d545759166ca5a10d69025b0b56c625b1916d64cc2b7312ecc99b3302ccd933712d40cf5073d49135286d4c035344d5a2756d1d5c4b60add846b615cd89136285d8c0b6344d8d93674c2d0a53c625610f3286ccc1b3366 ++
      wordBlock 18 43 0xdb1e4f3853ce5d890f63432dbc4baa12eb84ea0b3ad2d36f14f3a95670561195cd25758d68585a50d6c6acc8db3285cdbc73736d447b515ed4adb56f2d5d58b42d2d204b5002d418b6312d8d8b7162e884d48135400d63635b44d6f13686cda1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible27Modes.m1066.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 56 0x264692274912a4c1ab44579402b8407a20f5888d62ae19282ca7322a468aba2509d1474c531b216d186a661cd1256b4971225e489b1b298d8aba3310a4c42d316b4c631318d9181b4656d1c2d499d9281b4a56d463651d3a1c2a872b6223488bda2a1b8a872423690bda4cad26870a6312a8654c2a250a49a194a06a4234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible27Modes.m2362.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x240b8999026c78c588440b9115e499d5402b519c14c6a8687a1a9c8734222e0908ce44c89282e4ac892b2a4c2b29cc8a91a316b0c6344a1694234509d1474c88bca2ce2256b49712298d8aa1b2ae90c5ad318d9181b4656d26364a56d2c644b5921a1b872b62234888da22f68a86e2a1c90bda4cad25c589a1c316a21a1c88bc242f0499ca4234 ++
      wordBlock 18 6 0x2665522754a176209d4715610ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible27Modes.m2362.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x26c78c508314a0c78a44079102e4607929594b0954670531aa10ae8687a201d883d622e088bd62aa18b39644c892b224aca29cc8ab1a2ae88c5ac32e321429852a61a9989bc8942d25e48aba4310b4c5a9318d9195a499d92d64518d9467651d254c2d872b622f4908da42f6930b64cad25c58aba1519ca1cd488bc242f0250a497914b18a4acc ++
      wordBlock 18 1 0x14774⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible27Modes.m2362.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0x883da22b424478979426c78a73131620c70a465411c54481d526754b5812d61509c14c6a86a7222e08aa8640ab92b2a4cab254a4a7322a468ab1a32e3117514a1694274531b214a986a661ca98b38a42b4256b4971226c6cab1b2ae90c5ad4656d26764a56d2c64519d94749872b61cd288bda42f692a264cad25c58ab194b1954672872b24a8b ++
      wordBlock 18 3 0xc1ad4b58d4076⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible27Modes.m2362.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 54 0x31e29102e4607a1a1e8807622a088bd640ab90ac24cab933a8aba2316b1277251d3214a988bca26f28b388942d25e489b1b298d8ab1b2ae90c42d316a5195a4656d26364a56d2d64518d94749530b61cad8734a223688bd2423690bda4c2d932b4a6312ae8519584a5621cd4250a495a925c449791268661a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible27Modes.m2362.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0x501d8a731500ae223588a8222b08b09642b09122244a8932ac95292a468aba22b689175146565427451d314c6c852a61a998b08a4a0c250b495ad25c489b1b298d8aa1c2ac6cc42d316b4c63646069181b4656d1c2a470b526764a06d295b4b591463651d394c2d870b62234888da2a1b8a8709a1c318c919584a5614c2a870b24a8b930a89b19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible27Modes.m2362.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 55 0x2a2f66aa869c6cab396cd2a458451a1951d314c6c652a59a996a669aba2709d294e9a5b469cd1aa46ac074b09d1181a4656d1c2a470b52636499d9281b4a56d2c644b591463651d394c2d646ad99926664da0736a98daa646ae8dc1ad72a26911ba44769cd5a744aa076b01dac0f5b03dac4c9b133590aeb01cd2632⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible27Modes.m2362.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0xa7156a266a8bd91858465791a1c499d54b4b641b9a3a06ae81c4a8716a1ca88a53a29528a5b5a9716a7342c06bb09c2c6cab1bcacceab34a9423452d31a072706b1c27472e32a0f2a9bcaa91ab09d2cc6c4656d26764a56d2c644b591463651d3990ad681d9aa636a991aba4702b6a076a847ac075b01d92c6566641a075701cea0754b1894c2c ++
      wordBlock 18 5 0x11b5ea8bc994ad66655c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible27Modes.m2362.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨16,
      wordBlock 18 58 0xb14adaaa3460791c54499d52b614b5814b4b66a719b9c68e81aba0716a29528a5b5aa119a89c2a918ab396c133b09c2c468458451751460651b59509d14674652a59a99709d1ccaca53a696d1b01d2cc6c470b526364a56d2c64518d94c2d642ad90ad6a991aba4702b5ca89a446ea0f6a846ec075b133529584b195999072a2eac65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible27Modes.m2362.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 18 60 0xb1bd91616460791b5c47551263566e71a09d709c296d6a5c5a9cd0ab396c072b09c2c468b1422cd2a465651a19470a54b4c66a659b996a669c1ac72e31cdaca53a696d1a846aa672a9bcaace2b03d2c2f4b1332ccec465691c2d498d926764b5914631518d9467651d254c2d66649c076702b9ca89a7356a0f6b03d6c4cd519c9474a4b18aac62 ++
      wordBlock 18 5 0x2991eb1bd1c27671235c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible27Modes.m2362.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨18,
      wordBlock 18 60 0xb0bdac4ce4b585906e6aa65aaa1709c1c4a872e2e96d6a5c5aa135a8982a2f0ab182c133b09c2c468b14a2cc6a45d45195946d6594a96a66a9119a83caa672a9bcaace246069195b470a91c2d499d9281b519d94749530b590ab646ad91ad6664da0766ae8dca89a446e9d15a83dac076b03d92958518c9467272a2ea11d498c926724a0692c62 ++
      wordBlock 18 2 0x6426ea2f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible27Modes.m2362.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨19,
      wordBlock 18 58 0xb14ad181e465794b4b641b991ac66e71a898a41ba9528a73b29d10a9bc6c528465651b5949dc94b4c531b194a9656a5999166a65a99a6ae89c1ac709d294e9a5b469cd1a7446a0f2a9bcaace2b03d2c2f4b1331181b498d926764a06d295b4b591463666649a073681d9aa63a81cea076b01d9295851d29aba1702adca8bb01cd295a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible27Modes.m2362.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨20,
      wordBlock 18 56 0x689d5a3a5b142d94ada51b6952d530ad9a5c6a261aba072e2ec133b11a11751465651b59519d14b4c531b191a9666459b996ae89c27472e31cdaca53a69cd1a83caa6f2ab38ac274b1332ccec4606d195a470a91c2d4a06d4749642b591ab66649c075a446e911db13252c65518c9474aa7352a075a8476ac65498c9ca8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible27Modes.m2362.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨21,
      wordBlock 18 60 0x652b69d13a8bdac46d499d5a0b568e81a8986ae81ada5a5b5a9716a8982c133b14a2c6ca46d654c6c642a594a966a65a072709d1cb8c732b1cdaca54a69711a7446a0f2a9bcaa91aab38ac074b31b1195b499d9295b4b191467651d2590ab646b5a0766ae91c075702b6911ba744aa0f6b01d6c0f64a5612c6566641ca8bab196c4c8499c92c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible27Modes.m2362.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨22,
      wordBlock 18 57 0x19a9e460791d5452d2d909e66e71a898a5b5a9d10a8466ace5b04aec133b14a2c6ca46d65277251d314b4c656a5999166e65a99a6ae89c1ac72e31cdaca44669529a7346a0f2a9bcac0f4b0bd2c4ccb33b1195a4656d1c2d498d9295b4b591463651d254c2d642ad90ad6ae91c0ad72a269cd5a83dac0f551d29aba172a2d2d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible27Modes.m2362.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨23,
      wordBlock 18 55 0x1c5aca8bdac2f6530ad906e66e71c27072e2e9ceca84d6a6f1ab182c133b09c2c468b31a91751465651b5952d3191a9656a5cb8c736b294e9a5b46a672ab38ac2f4b1332ccec470b526764a06d2d64519d94c2d646ad99926664daba36ae91c076a7456a076a83daa11bb03d94632519c9aba1a847526324a0692c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible27Modes.m2362.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨24,
      wordBlock 18 55 0x2c50d4654126356a261aaa1712a2906ea8466a135b14211751465651b5951d3190a9652a59a996ae89c274a54a6a11ab01d2c274b31b1181a4656d1c2d498d926764a56d2c644b591463651d394c2d642ad91ad666499993681cda0766a98daa646ae8dca89a446e9d12a7456a076b01d91c2c530aaa11db01cd281a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible27Modes.m2362.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨25,
      wordBlock 18 56 0x652b5c4ad499d54b4b68e81ada5a41ba9468b01aec6cab1bcaccea46d65277252d3191a9666459b996a669aba2706b1c27472e3294e9a5b46a0f2b03d2c274b1331181b46569195b498d926764a56d2c64518d94676642b591ad681cdaa636a991aba4a734aa076b01d6c076470b12c6551d2999906ae86ac65b01cd4c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible27Modes.m2362.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨26,
      wordBlock 18 55 0x2c2f6662629468a5b5aa270b04cec468b34a91611460651a19519d194a966a65a99a6ae89c27472e31cdaca53a696d1a846ac074b31b11c2d498d9281b4b1914631518d94c2d642b591ab6664999936a991aba3701d5c0ad72a26911ba44769cd5a744aa0f6a846ec075b1326c4cd4b1954c2aab19526324a069ca8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible27Modes.m2362.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨27,
      wordBlock 18 53 0x14b4ba5b5a9716a7342a260ab396c06b458451819470a5423451d3194a966a65a072709d294e9a5b46a11aa9bcaa91ab01d2c274b31b1181b4656d2636499d9295b4b591463651d394c2d681d9aa636a991c0ad72a269cd2a83dac076b03dac4c9b13351c2c498c54672642b9c073a83d6c4c84b18aac62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible27Modes.m2362.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨42,
      wordBlock 18 55 0x1b5c12d2e2ca58b396ace508e882da2115304b4c852a616d186a662c22a5b469cd1aa46ac074b31b015ad0656c19920664c22f608d9023660a56c44c91133445ad8686e1cd5888d2223688bda2a1b8a872423690bda4a89a446e911da744aa076a846ec076b03d6c0f6b13361a1c870b22a19930aaa11db01ce1a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible27Modes.m2362.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨43,
      wordBlock 18 57 0x1995842b416d608e96101e8687a42339282e4c2ba5b5a9cd0b19cac6cab34a826f212d3226f28b38aa11aa9bcaa91ab31b015ad06348195b08bd8236608e90295b10bd845ad8686e1cad888d2223688bda2a1b8a872423690bda4cada744aa076a83dac075b01d8199008bc044c8116a21a1c88bc2a075b01cec4c892a324c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible27Modes.m2362.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨44,
      wordBlock 18 59 0x1b9cb14aec06d06358454b85b5a1a9c902ae9528a5b5a9c6ca7442a918ab182c133b14a014e9116b04dac85b469119a53a69529a5b469cd1a7446c074b09d0195b08e90295b10bd844c91133445ad870b61cad888da4a89930b64cada446e9cd5a83daa11bb01d6c4c9b133415a806560199008d802958115222a19a83d6ac65868664a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible27Modes.m2362.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨45,
      wordBlock 18 56 0xa64782b62900d6468e0635a102e85b5a2035888d696d6a6462a918ab396c072b14a2c6cab34a81b5908d8826f210dd045ac12d304dac870a626f2a5b469cd1a846aa672aa46ac0f4b1330199208e9042f6113344549870b6223688bd24236930b64cada7356c4cd0634022f0873522a1990bc2911ea7352a0f510bd2ac62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible27Modes.m2362.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨46,
      wordBlock 18 60 0x63584b4b85b5a20358aa862c25900ce40ab92b224c2b932ae96d6a63429cd0a84d6c133b11a2c672b1b2acc6a065641b590a66a14a986a6622f2898ca9119a5c469d11a83caa91aab38815ad06348195b06648199308bd8295b1152445ad870aa22f68a86e42f6930b6911ba4476a076a846ec076b03d818d008bc023600a56044c888bc24a8b ++
      wordBlock 18 1 0x2c276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible27Modes.m2362.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨47,
      wordBlock 18 60 0x912aea276aa46c195e12d2e1a1e88ac24c2b932ae906ea54a2a6f1aa462c528b1b281791066441b5908d8826f20a6684b4c85b461a99872a622f289bca2ce2a446694e9a54a696d1a7446ace2b31b2ccec06568195b06648236608e90295b115261a1b888d222368a86e2a1c908da911ba734aa073a81dac076065604548873524a8bb01cc15a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible27Modes.m2362.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨48,
      wordBlock 18 60 0x116ae223588ac22c2592a224c2b932a2a6f1b04cec270b1bcacd2a05e441959066441b5909bc82da210dd04b4c136b216d1888ca26f28a86a2c22a53a696d1a9bcaace2b01d2c4ccb31b2ccec056b4195a066481993116a445ad8686e1c2d8a86e4ac9930b6911ba44769d15a846eac64056a0199008e821caca7352a075056a442f492a324acc ++
      wordBlock 18 3 0x2c6f4a54b423a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible27Modes.m2362.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨49,
      wordBlock 18 57 0x22aa4063581d9408e944b4b85b5a1a9c902ae4caba5c5a98d0a71b2c133b09c2c6cab31a8195909bc845ac86a661ca988bca2ce2a44669529a5c469d11a99cac074b09d015ad06348195b08e90295b1152445ad872b61cd288bda42f6932b6911ba81daa11ba847aac64b01d6c076056a019900a56044c888bc24a8bab196c4c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible27Modes.m2362.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨50,
      wordBlock 18 57 0x2468e11d2a2035932ae9528a5b5a9d10a8466a918b04cec52809bc82d6212d304dac85b4626f28b38a9119a5b469cd1a7446a6f2ab38accec0656c19920a56c42f6113361c2d872b6223688bd2423690bda4ac9930b64cada446e9cd5a83daa11bb03d6c4cd065602360115221cd48a8664a8ba7352a0f5056a4295a10bd24acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible27Modes.m2362.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1066 : BetaIrreducible27Modes.m1066.Ranked models[3]! BetaPrefixes.p331 135 136 :=
  (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0)

theorem span2362 : BetaIrreducible27Modes.m2362.Ranked models[3]! BetaPrefixes.p331 0 29 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible27Rows43
