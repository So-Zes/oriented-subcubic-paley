module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible30Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible30Rows7

def input0 : Chunk := ⟨210,
      wordBlock 18 58 0xb84b5374e598296d646c1d9b99276e8de1ad7a609e9927ad72b429ad306b4c9af68abdaab446ed481bb192ecd54f1b9561355c4d575355e4d59445a511e85c7ae35eb9d7ae96b42aad6aabcaeb9429b0a96e119b8816e99ab446b41d2d0f1b5112d503b7346dd13b846ae444558c558435a069d993b94153c2e4f59956337a112bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible30Modes.m988.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨211,
      wordBlock 18 58 0x6e05936164dc5968d26e44ae58dbb695374e59b2969025b591b0766e409dba4786b5ea1cac0bab06eac3dab12eb40cedd94b8176ec655584d565355d4d69447a271ea657aa75eb8d7ae76b52aaf399674c6e989ba66741d1e885b84693c625610d68426e109d0737610dea8cb91153c2e4f599563356111684476211d994ad40ae502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible30Modes.m988.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨212,
      wordBlock 18 60 0x5650d5c54571915d945b195baa16ed85d0b37640dda8b76e91e19d786b5eba4ac0bab0f6ad306b4c9ad4a6d11bb44ced4c9b7192dd94b8076e05db9236ec64bb1953c2655c4d574b55d4d57735a171e89c7ae35eb9daf2babcd6af39abcee4f0a53d61559d1b0a96e21ad0f1b540d56317620dea8cb5406e4cd4f0b958445a111d84476651e844 ++
      wordBlock 18 13 0x16dad6ed26e5adbb6b157335983566cdac4a6b4ce4dd2556d155c455913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible30Modes.m988.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨213,
      wordBlock 18 60 0x7856936724f6a956d155d455d945a16969425b0b56c625b591b0766ed85e91a7ad71eba4ac3bab12ead326b5a9af68ad4c1b7652e01db9216e48db9316ec6256511e984af4b93d6159d31681d6c2a5b1a96c6a9b8466e219ba626e999bba276205d991ad41ad0f1b43d1563159d2968426c2b9bba17a10ae4cd4f0b9d9947aa36b442af19ae502 ++
      wordBlock 18 2 0xb560566cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible30Modes.m988.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨214,
      wordBlock 18 60 0x55c45581359b2969025a4696c2d5b189b0766e649bb61742cdd98376a2ddba3786b5e902ac1bab0eeac3dab4a9b40ced11bb44ced481b8076ec625584d571355d2d575355dcdea1d7ae35eb9d7ae96b52aaf1babd16b94293d615a075b1aa6e119b8816e999d881b7446dd134e1093c2a4f189681a7664eb501b5406e11db94153c66558cee4ca ++
      wordBlock 18 3 0x1e9857a6553676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible30Modes.m988.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨215,
      wordBlock 18 60 0x76c6d660c7ae895d945b0b16c645b591b0766e649bb6176a2ddba47a669eb5c7ae31eb9c7ae92b4a9ad6a6bda2b446ed481b7192ecd25584d57135a512b4eaad6aae4c2558d1b0a96c6a5b1aa6e119b8816e999bba2741d2b446b43c6d443b7346dd11b744ee444b93313d625610d674a741cdd883ad4053c2e558cd681c76651e844af19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible30Modes.m988.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨216,
      wordBlock 18 60 0xbb6b2bda14dd25577157651660a59b296c2d6e609b9926ed85d0337644dda8c782b6b4c9ad6a6bda2b40ced4c9b7192dd94b8176e48d5584d57135a511ea1d7a995eb8d7ae76b52ab930ae50a4f585567459d31b1aa741d1e845b43c6d503b7346dd13b9112e4cc4f0a93d6259d29681a6ee85d993b8475563356111d84476651e8447aa36b502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible30Modes.m988.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨217,
      wordBlock 18 60 0x4f4b936725650d595b571515d9459b2969025a469b06e6ed85e19d786b5e85a7ae31eba4ac1bab076ac3bab0f6ac4bab529af38ad133b7652e05dbb18aec65bb349571355d2dd8547a271ea657aa75eb8d7ae96b4eaaf35abce6af45ae50a4f58556746e205ba626e999d074ad11add114f189d883ad406d50156111684476211d9947aa36b502 ++
      wordBlock 18 2 0xb8676e58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible30Modes.m988.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨218,
      wordBlock 18 60 0x5a5096c2d5b591b9826ed85d0b37644dda8976a2ddba47a649eb5c7ae31eb9c7ae92b0f6ad2a6b5a9af3aabda2b446ed133b5206d4c9b7652e01db9216e48db93153c2655c4d57735635159545a511d9847a876b5aaaf2babcd6af3b9674c5a075b1a96c6a9b8816e219bba2b43d2d503b7446dd1359d29bba1ad406e4cd4f0b9d9947aa36e4ca ++
      wordBlock 18 8 0x4d839573159835363655c4559435765166ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible30Modes.m988.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨219,
      wordBlock 18 54 0x4dd255751598296c2d5b591b0767644deb5c7ae32b06ead326b5a9b44cedd94b8076ec625584d571356511e9847a671ea1d7ac75eb8d7ae75eba5ad0aab52aaf4593d6159d31b1a96e989ba666ee8ab446b43c6d503b7346dd13b846938424f189674a5a109b8426ee86e11db94153c66558cdd994ad40ae442⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible30Modes.m988.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨220,
      wordBlock 18 59 0x1660c7a656dd934d8d93c225982969025b591b0766ed85da8976e8de1ad7a409e9927ad72b02eac1bab529af4aabda2b40ced11bb5206e01dbb191561355c4d575355e4d581456511e85c7a875eb8d7ae75eba5559d1674c6c2a5b1aa6e119b8816e999bba2ad11ad074b510edd11b744ee11a7664eb501b8476e5054f0b93c665a112b502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible30Modes.m988.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨221,
      wordBlock 18 60 0x59832d4844dd2556d15606db0766ed85d03376e91e1ad7a66ab02ead326b5a9af68abdaab5306dc54b7652e05db9216e48dbb196ecd25584d565355d4dea657aa75eb8d7ae76b5aa558d156746c6a5b1aa6e119ba666ee89d07476645e845ad11ad0f1b43d2e4cc4f589584359d29695a7aa32dcd4b91153c2e4f599d84476651e884af19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible30Modes.m988.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨222,
      wordBlock 18 60 0x4f6a95c5457191660a5a409b992740cdd98376e8de19d786b5e9827ae92b429ad306b4c9ad3a6bda2b5206dc64b7652e05dbb192ecd54f099561355c4d57937a995eb1d7ae35eb9dad6aabcaeaf35abce6b942956746c2a5b8816e219d0747a116d444b540edd13b911156315a069b0ae7664ee11db94153c2e558cd58445a111d84476211d994 ++
      wordBlock 18 5 0x1360959e296d15b84b53da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible30Modes.m988.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨223,
      wordBlock 18 58 0x59831660d4dd39561155b455c5459b2969025b0b56c625b191b06e6c1d9da897a169ea647ad32b12ead0a6b4c1ad326bceab5206e485bb192ecd55584d575356051595476151ea1dad4aabce6af4b9674c6c2a5b8866e989ba6676206d074b43c6dcd1b84693c62558c558436c2b9b842741cee4cd4f59968447aa36b502af19ae502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible30Modes.m988.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨238,
      wordBlock 18 54 0x1610c699a9686e6a0c9ad726cd5ad206b4e9af6aad4c9b8076ec640cb0432e116510595419608658a1a11232218cb063c268f29a3d669aa76b42aaf1babce60ce8858d1ad11ad074b43c6d443b744ee11ab911033661664c64cd8ca1a3c2ab41cee11db9336e5050d6a852f11a57252819aa36b502af19ae502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible30Modes.m988.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨239,
      wordBlock 18 60 0xcc1858431650c59531656c63a41923468421a40a32668f34a52b49686e5a8c989126b4c9b2b6b02eac1bab0eeac3dab12eaf38adc54b8176e48dbb18aec64bb44834420d30834ea1661064c21a51069848f35a3d669aa76bce6af3babd16b9428654c948ce62859ab2ab446ad41ad074b510ed4440cd9a528498a126a8cb41cc5994af19ae4ca ++
      wordBlock 18 4 0xe44a5b639b0905373⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible30Modes.m988.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨240,
      wordBlock 18 60 0xad21abd290cb1834a91620c59431654c64851923464c58ca9a32e68cbda5a1996a2e5ac99b356b02eac2bab0f6ad0a6b529b446ed4c9b7652e05db9236ec64bb19432e10cc04530114d0458441661068448c88632a18cb063c2694b06bcaeaf35ad074b43c6d444b540edd138ca1a52849aa32e445b9334336114bc459948f0ba3cae9a8766acd ++
      wordBlock 18 1 0x2edad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible30Modes.m988.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨241,
      wordBlock 18 51 0x23d62968665acc97652b076b5206e48dbb18832c10d308358214e0459841930868c41a610699c8c88632c18ce863c2694b066a9dad3aabceeaf45858d116644654cb43c6e11a0d6a452f41a56a328694bd2bc62b933433610ce8435aa1665064ca1952a3c2e948c652819aa36b442ad40ae442⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible30Modes.m988.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨242,
      wordBlock 18 60 0xc99832e60e308399215504595b1660c65851963468d21a608699a8cb1a32e68ea263aa18ed865a1b96a265a8b9b0b66cd2ac1bab076ac3dab12eaf38ad033b446ed133b5206e01dbb18833010cd04358214dc63cd68f39a3cee9a836b42aaf1babcee0ce8a5233b7446dd131664ebc62b5406e5050d6a864ca8ca0652819a876b442b910ae4ca ++
      wordBlock 18 7 0x25b5996d6ee40d9ae94699d98b0ab0f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible30Modes.m988.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨243,
      wordBlock 18 54 0xb416e5d918f6aa5a1b96a2e6c2cac0bab4e9af3aabdaab5326ec64bb34833010d30835420d60853811661064c21a510699c8cb0633a18f09a3d66166463ca994a0eb446b41d2d0f4b510ed503b7346dd13b9112e4cc0cd9835a91a56a52349a8726accb41cc33610d6a858d419328654a8ca065281af19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible30Modes.m988.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨244,
      wordBlock 18 56 0xaf6a439921532469028f68a5a1b96a326c2dad3a6bda2b40cedc64b8176ec650d30859841a31069841a67232c18ce8652c19a8366a9dad0aae4c20cd8a52339ab2ad074b43c6d444b540edd13b933035a91664c695a8f0aa528494bd25cd498a126a8cb8476e445b941433610ce8435aa14bc4599419328695c9aa36e4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible30Modes.m988.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨245,
      wordBlock 18 60 0x9899055491656c63a419214648d1963465ad8c99a32f68ea863b618f34a527496a2e5a8c98912b06eac3dab4a9ad4a6bcd2af38ad133b5206dc54b8176ec65bb34833010cd0434420d30834ea14c0458841661068441a210699c8ca863cd68f39a6a9daf4bae50a9ab2ad074b744ee11a9aa32bc62b5406e44516652328194a066a8daf19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible30Modes.m988.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨246,
      wordBlock 18 54 0xad21a3236968665a8b96b325d94ad3a6bdaab44ced481b5326e01db923433010d30835420d608530114e0459841930865821a610699c8cb0633a18f09a3ca694b06b4c2af39abceeb9308336216646528398a16d0f1b540edd11b744c35a91a56a32869ab3033610d6a852f116650695c8ca063c2e9aa36e4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible30Modes.m988.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨247,
      wordBlock 18 57 0x263a494e0662428c99a3ac99686e5d949b0b6b076ad3a6d033b446eec620cb0434c20d508534114dc459441661068c41a51232c194b066a0dad0aabc6eaf35abd160cd8833a2948ce6acaad41ad0f1b540edcd1b933035a914bd059931a56a5cd49ab32bc62b8476e5050cd8433a116350599419328654a9a876b442af19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible30Modes.m988.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨248,
      wordBlock 18 60 0xb902852431510ed1310d2a46364196b469921a66a32668ea263da29686e5a8996a2e62449ad326b5cac1dab4a9af68abdaab5206e01dbb19033010cd04358214c0458441651065821962868448f09a52b19a836b42aad4aabc6e948ce5283b41d2d443b5112dd11b744c33661664e6a1cb41cee11d0cd84695c8ca063c2e94a06b502af19ae502 ++
      wordBlock 18 1 0x25b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible30Modes.m988.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨249,
      wordBlock 18 49 0x25c131a66a3d629686eb02ead3a6bda2af6aad4c9b8176e48dbb192ec65bb34832c10d508358214e0459841930a32c18f09a3d6694b06bc6e166465233ad11ad074b43c6d443b7346e4440cd9835a914bd0695a948d25cd498a126a8cb41cc33610ce8435aa166526a8daf19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible30Modes.m988.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨250,
      wordBlock 18 59 0x69051532462441a408699a8cbda3ac99686e5a8996a326cd5ad206b4a9af6aad033b446ed4c9b8176ec64bb19432c10d608598419608658a1a110699c8c88632c18f09a3ce694b066a9dad0aabce6af3b833a2948ced074b43c6d444b744ee11a1664c64cd8ca1a3c2a94a126a8cb9116e4cd0d6a852f11665232818f2ba6a1d9aa36e502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible30Modes.m988.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨251,
      wordBlock 18 60 0x15324594319234691a8f34a5a1b96a265ac9ac1dab0f6ac4bab481ad3a6d481b8076e485bb18aec64bb35432c10cb8434c20d3a858441655064421930868441a51232218cb063c268f59a52c1ad3aabc6eaf2babce6af45858d198a16b506b41d2d0f10cd9a3286948d2bc62b41cee4cd14bc464ca1a57232818f2ba523194a066a8dad10ae4ca ++
      wordBlock 18 1 0x2e05c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible30Modes.m988.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨294,
      wordBlock 18 50 0xb53273712d58c760add8d91e81c7a571eb8dad0aab5aaaf2babcd6af39abceeb942b52b1d5d2f5753d5dcdb0a96e205b8866e999d0747a216b446b43c6d443b5112d503b7346dd13b846b30a9d4c0f615cd8a176305d9a37674c7664ee4cdccd99d8447a111ea8dad40b3281d4a075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible30Modes.m988.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨295,
      wordBlock 18 55 0x1b8166e40ab0f6b7652ec65cc0bb312ecdc5b5033d45cf52b4d4dd3609dd9b2b670a7a571ea9d7ae35eb9d7ae96b4eaad4aabc6eaf35abce6af45b5633d59cf574bd5d4f57736e989ba66ad11ab506b510f3302d85736285d8c0b668cd9a35b842741cdd843b91173366d8a11d84476211d9947a211ea8db932ae502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible30Modes.m988.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span988 : BetaIrreducible30Modes.m988.Ranked models[3]! BetaPrefixes.p331 74 104 :=
  (((((ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible30Rows7
