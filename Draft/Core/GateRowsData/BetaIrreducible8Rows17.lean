module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows17

def input0 : Chunk := ⟨199,
      wordBlock 18 60 0x96910b6362ed84d63635c40e48539234e5ad39a34eaca3ae88eba44d8d9574c55e515d615765166ca5a409691a5b59232668cbda3cd28f5863daa948da5a899765262809b348d4d139654ebac8cb3a3cf298a20b7a22ec08db9439c08eb024d8b936464e0b95644599116c448c8ba3a818f2065ad197204d7944e1193d6159d326aca5987662ca ++
      wordBlock 18 11 0x169aa94878db5c96d726daa35358d61e2d0d938365757252d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m1110.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨203,
      wordBlock 18 60 0x3ac0d56465a52e3c8594b5a5c802d204b6362ed84d48139234e5003940ce54c396b4e6ca3ac6d39025634559135656d5d9459b2969595b0b56d648c8da32668ca1633a28ed863cad949125a1b96b265d94989126a889b2b4e5955658e32ce2dc08b7aa350ccdb0339075362e4d919382e560cd6c445b5325a339b074d5133565138664e58662ca ++
      wordBlock 18 3 0xd61e4f0d66a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m1110.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨204,
      wordBlock 18 60 0x9b6a8d61e9a8acb4362d6956d028ebc4bb6139234e5ad39a34eaca5644d5d9459b2a3ac98f3463cd28f68a5a1b976526a1b9aa226cd239654ebac4e181575c5658e3aa88f3c4b7022de88bb02350ccda3336c0cdb9439c08eb024d8b936464d9995644560cd66445b1123a818f2065a3396a065ad19b328d50335e513d619ab28e61d4e585661d ++
      wordBlock 18 2 0x5a0ad6daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m1110.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨206,
      wordBlock 18 60 0x8cb5a3c859486e52d694e525a4496b5a5c1b9886e6a442d204b4a92ed84d48136e90e5003940ceb4c4e10139024f0b5584056345595b5744d68405a40969595a56d6c2d8c8da32468c99a3a668ed863cd28f68a52f696a265cd2989126a8935344ebac4e18232ce8f3c8d433368ccdb0336e523a8196a066c1d9b2166c8d9b328d5033544d3961 ++
      wordBlock 18 13 0xb4f19ad2cea2b4f0d6634b9a8acba363506ce51b5652d68ca5a52d6d4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m1110.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨210,
      wordBlock 18 55 0x168ca5a52d6d4b78696ec8d4f0b5581b5744d69025b0b5b0766e215e1ad7ad32b0f6ad2a6d11bb511add125658d67596e695e9a27a696b4d6b5359362e4d91936664dd85ba4676911db9478235e88dac19ad113b53c6e0cabb32aed02bb469681d6c6a9ba66741d1e885ad11ad0f1b744db0816e689d044b4112e102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m1110.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨211,
      wordBlock 18 60 0xb96b2e5ad4f0d5561e5710167025a329db137a6aab0ceb9076e518bb235363659b2969026c1d9d03376649dba4786b1e8807a409e91a7ad32b0f6af192d0f6b446ed440b5402e500bb1915c7059c69ba2eb5652e1034d8b93666571116c1d5b531d19476911db947a912b0664e119b8466e999d074b5111b0466e199b9a2b4112d103b71d2e044 ++
      wordBlock 18 10 0xb80adea2b59eaab5a54dc49eb4b7ad6ebda5b90b6e4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m1110.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨212,
      wordBlock 18 60 0xb90b6e489b96b5561e571015d5c5a52de195ad1dae51bbb23557495656d5d9459d256c2d6c1d9b1ad6e101b8806ed85d0767644dda89786b5ea89ac3dab42ead33abc64b41dadd94b8076e4c9b940eec6455d65d046ad346d0464d91936664dd8558335b1116d4c6c199e08dad19ad0d16e206d4444e585661d6c119b0816eaa5d081b544edc74 ++
      wordBlock 18 5 0x169037686de9037ad2ee1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m1110.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨213,
      wordBlock 18 60 0xb96b55d5c598b567025a3296d0255d25b0766e649da8978075e0ad7a409e9927ae8ab076b43dad446b7652e01db9235575c7a689ebaaad346bcf1b411ad4d64d8b936664dd85382e559115c44599116c445b5316d5c6ea05da44769d1db9478235ea44ad19aec44bb32938466c2a5b8466ee895c7459875b0466c205b8666e689baa9b5346dc74 ++
      wordBlock 18 2 0x7407ae1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m1110.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨214,
      wordBlock 18 60 0x558793d025a52d6d025b52dba4078689e1a57a902b4f1bb23539024f6a956765606d58465644d5d1359b2969026e981bb61740cdd84676649e1adad206b4a9af34abda2b40ced11bb5326dd12b8076e50359c69b0857a689362e4d91936664e0b9b1a26ea05e08d7a236e0cabb32aed1a4e119e885b744d3961570cdb8666e68ad4d1b544ee102 ++
      wordBlock 18 6 0x6c0d558d676d6ebda5b406d3c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m1110.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨215,
      wordBlock 18 60 0x5a0ad36f15b6a9e9037ad2d67025a52ee5185644d66ca6c1d9d9137aa21eba2ac0bab0f6ad206bca9af346d11bb5102dd94b846ee503bb191386055d71671a6e181baa87aeaab4d1af3c6e1035591158335711166445b1116d4c6ea05d19476911db94af40aecca6e999bba2741d1d8814e585675c6c119bbaaac11ad044b5346d513b71d2dcf1 ++
      wordBlock 18 2 0x780aee42b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m1110.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨216,
      wordBlock 18 60 0x6c0d6b1a5ad69536f1b406ee5ad4f0d55c1b5a0b5694b5b52d581b5640d5d1359b296c2d6e215bb61786b6b1aaaf346bdaab40ced11bb5102d500bb191671a6c215b9a57a695ebaaaf3c6d510b56513761559115833599116c1d5b531da44769d1da8176e51e08d7a236d113b7112e0ca4f585681d6c6a9bba2b8469b9a26eaa5bbaaac40ae102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m1110.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨217,
      wordBlock 18 60 0x5587937aa5710167025a329694b6ea01da40769c1db037a6a9ea40ad3c6e518bb46136364e40956365606d5913575915d9459b29681b5b0b5ba606ed85d8467644dd99276a25e9027aa21ea89ad206b4c9af192d4c9b9236e4c9b940eec6459c69baa8ad345362e4d91936664e0b95c445b531ba81b51d1b846b511138664e585b866b5346d513 ++
      wordBlock 18 14 0x55b39ea2b7686ddb5b7a86deb4b7ad6ebda5af6b2e42db92b6eda5bb6b53c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m1110.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨218,
      wordBlock 18 60 0x7ad2ee5ad598b567025a52d6d02ad1d9591359b29b0767644de0ad7aa25eb1a7ad71eba2b7652e01db9236e503bb191575c6e181baa87aeaab4d1b411ad4d64d8b936464d9995644560cd5c44599116c4476911da7478236b066ad19abd02bb32aed02bb4693d616c2a5b8816ee89d881b43c5396159875b0466c205baa9ac11ad4d1b544edc74 ++
      wordBlock 18 2 0x7686de903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m1110.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨219,
      wordBlock 18 60 0xaf696d01b4f0d5561e5a52d6d4baf2055d1359b2969025b0b5bb617644de0ad786b5e995af2a6bdaab40ced11bbb191575c6c215e9a57aeaabcf14d8b936464d99937614e0b95644560cd5c445b0756d4c6ea05da44769d1da8176e51e88d7a912d113b740ee0cabb32aed024e1193d61559d1681d6ee8adcd1b744ee11a6e199b9a2ac40ae102 ++
      wordBlock 18 1 0x1b035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m1110.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨220,
      wordBlock 18 58 0xaf6953c355a329694b5b52de1a5ad3c6ec8d4f0b5581b5744d68405a4096c2d6c1d9b1ad6e101e1ad7a469eb4c7ad72b0f6ad206b4a9af68ad11bb9102e5034e181b9a5ad34558335b075ba8174651da44769d1db9478236b066b53c6e0cabb32aed02bb469681d6c6a9ba66741d1d8817a216dd134e585b9a274112b046b4112d4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m1110.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨221,
      wordBlock 18 60 0x7ae4ab0d6af206e41d4f0b53daa55b4566ca5b0b5b0766ea25eb1a7ad71eba2ac3dabca9af346bda2af6aad0f6b446edd94b846ee48d55d715c7059c69ebaa7aeb2bcf1b5442d594b71c2e1034dd8556445711166445b111ba8174651da4476a05db94bb329567459d31ba666ee89d074b5112e44459d71b0466eaa5bbaaac11ad044b440edc74 ++
      wordBlock 18 8 0xad69536f17ad2ee4adb96b53c354d9916702⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m1110.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨222,
      wordBlock 18 56 0x5706d68ca5a52d6d4bbb23557495606d595b5765169025b0b5b0766e215d913786b5e995ac3dab4a9b446edd125658d67596e695d0467a68ab4d6b411ad510b5651362e4d91936664dd8558335b1116d4c5b571b1a26e6a9e08d7a236b066b832aeccabb409681d7a216b446b5112dd1359875b0466c205b9a2b71d2e102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m1110.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨223,
      wordBlock 18 60 0x7ad2ee5ad55879662d59c09db1378695e9aaad3d9567055b4557495611966ca5a101b07676e91e1ad7a409e91a7a649eb4c7ae92b0f6ad2a6b4ceb43dad11bb511ad481b5326e01db9235575959d65bbacad346d4d6b840d362e4d999376174651da4476e51e08dac19ab4666e119ba66741d1661d6c119b0816e199b9a278216d044b5346e044 ++
      wordBlock 18 3 0x1ea2b6c656b5a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m1110.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨238,
      wordBlock 18 60 0x8ebda5ad6bb23432460c99834811491059031656c6485196b468851a46a32368cbda3cad8f34a52f69686e62449a86e6c2d9b34ab076ac3dad11bb511adcd2b744ae01db9216e48db932432ce0d34439a514d30634b1a68a5cf2ad346d4d60e6a85394153c468ca8c8ba6c8dac19ad0d1b444ee0cabb40ab446b43c6dd130e688634c970ced044 ++
      wordBlock 18 4 0x1511abda59a8ae3a36⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m1110.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨239,
      wordBlock 18 60 0x8e8da3af696b5ad0d6bb23432f60ce94524414c0c54441553058d61923465ad1a408691a8c8da32858ce8a3a668f2b6528094bda5a1b976526a1b9ad726c2dac0bab0f6af192d11bb5102dd10b7652e11b0cb3a32ceb5442e1030cea839aa18d725a33988766c859b236b06619532523398a16d074b5112e4440e688559418b28634c98b2ad044 ++
      wordBlock 18 6 0xd2145480ad216bda59a8ac35a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m1110.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨240,
      wordBlock 18 60 0x988b6b4f6bb23433a50d20438d11511059031656c63a519214654b196b632808ca163b618f0b63cad949d25a1b96a265d94989126a899b0b6b076ad0bab4a9ad33abc60af192dd94b8076e48db9326e503bb190534c1658c6595ac206b4d1b411ad4d6b82145394153c458f118d723a81968ce5a819b2166c8dac19ad0d1b5110396115652628d ++
      wordBlock 18 7 0x690396d6ebda58f0d66a2b0d694694b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m1110.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨241,
      wordBlock 18 60 0x18ea865a51a6aa5b949a91034811635864851a40869928c8da328094a0252f696a266b5cac1dab0f6ad2a6bc64b511add94b8076e48dbb192ecd20cb3834d60e19854d61a68a32ce8f3c66288ad35abcf1af3cad046b4206d4d6b821433aa0e6a854f11a32a3a818f206b066ad19aec44bb32aed1a0ce8a3ca99ab2ab446b734662cab5346dc74 ++
      wordBlock 18 5 0x2521e1611a5b5cb80b66baa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m1110.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨242,
      wordBlock 18 60 0x1a52c69ad8ebc63c8594b5ab4f1b834aec8d0d204384616358595b1a214695b1a65632468c99a3ac98f68a52f69686e62809a86e6a889b0b66cad9b34ab440ad206bcd2b40ced440b5326dd12b8076e5030cb3834d10e69469a28eaa23cf298a22b4d1af3cae085153c468ca8ea065a3396a06bd02b832833a2b540edd13b846a62cab440ed513 ++
      wordBlock 18 10 0x1611864889491a5b5baf696d01b8f0d66a2b0e3d863aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m1110.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨243,
      wordBlock 18 60 0x8e8da5ad6b435832f60d204554b1656c63a41952e3a668f34a524494bda5a1b9a86e6a889ad726cd2ac3dab481af192bcd2af68abdaab5102dd94b846ee503bb19032ce0d344596318d2e32ce8eaa23cf1ad346bcf1b840c5394163c4635c8ea063c81968ce5a8196bc66ccaac19aeccabb46a6acab540edcd10e586d044b440ed513b73c6e044 ++
      wordBlock 18 6 0xb80ac690396d726daa9a8ac555b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m1110.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨244,
      wordBlock 18 60 0xb406e3c359aeaab0851a52e3af196e525c1b988b433a51511059031656c65ad1a56e3285949125274976526c2d9b2b6b440af182bc64af346d033b446ee48dbb19039a514d3069a58eeaa3cf18f3cabcf1b5442e08514e50635c1957068ca8ea063c8196a065ad19b076e0cabb32a5cd198a16d444b744ee4440e68855948eaa6628dac40adcf1 ++
      wordBlock 18 3 0x2b0350d2165b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m1110.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨245,
      wordBlock 18 60 0xad3c6ec8d0cbd833a50d20454441640c630218e9464851952c65ad1a408691a1a56e32468c99a32858ed8652f69686e5d949aa266c2d9b2b6b440ad206b500af182bc64b7442dd94b9236e5030cb38534c1658eb4d1b71c033aa0e6a85394153c6322e8ea065a3396a065ad1988766c8db7112ec4498a16d444b911039610e688559498b2ad513 ++
      wordBlock 18 8 0xb506e5b5baf6963c359a8ac38f614d723af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m1110.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨246,
      wordBlock 18 60 0x1a52c34810e344554b1640c59131656c64851923465ad1a564695b8ee8a5a1b976526a1b9ad72b076ac3dab4a9ad33abca9af346bdaab43dad446b7652e01db9102e48db940eec640d35854d6196563aa88f3c6b081af3c6bcf2b411ad081b535ae085153c63a818f2065a3396a065af197206b066ad19aec44bb32aed1a9ab283961b5346dc74 ++
      wordBlock 18 11 0x68801a40e5b5cb533ae02d0e1826baa0e32438f11556c594b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m1110.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨247,
      wordBlock 18 60 0x18ea8694b1a6b652d6969125b949706eb0d2b823432f60e11858d61640c59131656c68851a348691a1a56e32668eb263aca8f3463cd28f68a52f698a026b5c9b2b6bcd1af44ad033b43cadc64b744ae01dbb19032ce0e69469a21a6963cf198a22bcf1b821468ca8ea065a8196b465af1b444edc44b832aecca0ce8add13b846a3aa998b2ad103 ++
      wordBlock 18 8 0xac0d4584696d72d01b8f0d66baaac214594b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m1110.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨248,
      wordBlock 18 60 0x1a6b63a3696b5ad0d6bb23434810e20452441552c68851a56e32368cbda3a668eb3a3b619491252f6989126a1b9ad726cadac1dab0f6ad102b481af34ad11bb744ae01db9102e503bb34832ce0d34439a518d2e3aa88f3cab4d10d58439aa14e5068ca8c8ba5a8196b465af19b216b066b832aeccab540edd13b846839a218d32d044b440ed513 ++
      wordBlock 18 4 0x96d72bda59a8ac555b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m1110.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨249,
      wordBlock 18 60 0x8e8da5ad6988b6d0d60ce9453031511063a51923465ac196b632f68e99a3cd28f58652f69686e6c2d9b2b6b076ac3dab500af192bcd1af68abdaab43dad11bb7652e11bbb19032ce14d30634b1965632ce8f3cabcf1b5442e10314e50635c8c8ba3a818f2065a3396a065ad196bc65c8198876ecca98a166acab5112dcd1b911055948eaa6d044 ++
      wordBlock 18 5 0x348518c0e6baa0d694535c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m1110.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1110 : BetaIrreducible8Modes.m1110.Ranked models[3]! BetaPrefixes.p331 70 100 :=
  (((((ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows17
