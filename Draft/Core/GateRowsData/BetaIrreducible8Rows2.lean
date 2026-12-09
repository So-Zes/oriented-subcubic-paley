module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows2

def input0 : Chunk := ⟨146,
      wordBlock 18 59 0xaa81c591316642aa25224052649135c526ab41132b694c03331bc8c79245e51226049d254033509c146ca51bcb14a8c6d732035c9a272b61d03cb4488d12a347122a694ac35330cd29a5c54432085c8a374103d1c68951826e50a41d290d528354b565482b5252d4d4bc4aa31310c4c6095ac25e51281d4b5849bac32ea9175cc5d732759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m3216.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨147,
      wordBlock 18 59 0xaa8951e4b248dc9400982e326a947aa26460ada531a20c79232a212260489c14840c52a32670c9a234302d122344a8d152f4670d1c4b4b4b26aa0ac354619b1510c6aa32961d2aa0962e29074a5a5310cd162e460b91d5c520cd48705252f12a8c4c43135cc5aa0971026c60ab184a5652c60519c0959425878a718328ad161e4b0d71718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m3216.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨148,
      wordBlock 18 59 0x31666c411b451345eb147aad1c089d943286cca88336a91d64476b127495210314a8c6443268dd122344a8d1c4b4a88d2d2cc513461814cf2c54431aa8c82172961d1c6b4aa8250789b1026e50a51829694a7a5310ccc7aa328cd162e49d852870520ad48705252f2161c9d84942e25e509b18498d52d61258789bac29875161e45d712860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m3216.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨149,
      wordBlock 18 60 0xc82374113264409b5c280d4ab612b694c79232b28cb1a475911dac48981227049d252840521031b5cc80d720adc99c32689d00af4033d03cb411bd1c48a9a5330cd1866c82172288d040c9b94460b91d5c4a0d548705252d4d4bc4aa31310c4c63276125c409794499c14670c5c43468825878971826eb0a71832ea9175c49d652860c5c632718 ++
      wordBlock 18 1 0xa1a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m3216.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨150,
      wordBlock 18 60 0xc92271046448b9135c508ad49aac95874113d0c4c91ac26e90a01d280d4ada5306a8cdaa4a981402b500cd484052d2d4daac4d9314a8c64431918c6c63201dc82b72959cad8740f2d046f4488d12a34a882a694ac353144ccc33461811a2e50d2f1510c8217410326c40c433328cd28704b0754d4b26878ab18310ad2959c45709a2e328ad2961 ++
      wordBlock 18 10 0x2aa04cd0344e5113acc4198aa893364912465264b1266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m3216.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨151,
      wordBlock 18 60 0x44d7147aac9a074113d1c089ba4276509dac29bc4ada531b28c79232b291794489812270500cd46ca51bc94b4bc52a32270c8c032689cad672b61d00cf411bd08cf4280d12a347122b0d51a2e50d2f1510c8a374103d1c68951826e50a41d290d4a5a5328cd27614b07712a8c4c432761256b09794268792d61c45709a2e328ad175c49d654c70 ++
      wordBlock 18 8 0xc59934b0344d91224050903248dcaa271046⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m3216.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨152,
      wordBlock 18 60 0x44d7116464599949aac9a1726add044c9d94276b0a6f12b694c4a8336a91c64476511dac48565227049d25402b500cd4270c4d9314a8c5b5b20adc8c03268dc9bc74033d03cb411bd122344a82a694cc334a6971510c8a374103258b8a43529e952835520ad494b5352f12a8c4c632761d052c942e298d5281d4b180951025878a61d49d674288 ++
      wordBlock 18 8 0x29a14c8cac5998cd9244d9122405264b1046⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m3216.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨153,
      wordBlock 18 59 0xc6804691b1066c92371046c823741132a460c68831e4920354a461402b500cd46ca521014b4bc80d720adc83c72300c99c3268dd046f4233d1c4894d6461991a2e50d2f208526e50a43529694a7a531ea9182e49d852870c4aa32318d0aa346a825c409a1e298d52670519c3115cc5c434688258789a2e29874ca2b49d652860c5c632718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m3216.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨196,
      wordBlock 18 60 0x39234e81d3ad30eba44dd25523355b4557495640d59135744d5d635a4096b4c5b0b632668d0ba3a668eb3a3da294912548195b4656f19686e624499a366b5c9b0b66cad9b348b9a23440cd4d138408e5953aeb139a25411157595658d604458d323cf29420654d198216634c368ccdb0336e51362e4dd865a339b0766cca2d0b9681d948cce61d ++
      wordBlock 18 5 0xe9a554d3234d635204e485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m3216.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨197,
      wordBlock 18 60 0x94d31322e59c0a6a442d8d8dba439234e54c396b4e91a3ae9136364e40952445759166ca5a4696b4c8c99a32f68e99a5033949125a1b9765264859923666ca9ad326c2d2e688d10358d31671a971d0b62e2dc08b7a2368ccdb1336e50e41d4d8b936464d999382e571116d4c5b572322e968ce6c1d9b215384698a14ba2e35650e71a4e19a62ca ++
      wordBlock 18 6 0x2e0da54449769264443a689534c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m3216.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨199,
      wordBlock 18 60 0x2e0d9330258c08e9a28d358b9aa4c8b93836990766a449b110d48135bc4dd9439214e48d3ad31302e4e409574c5807569025a46a32668ce8a3cd28f68a50f196a26601d9ad70b9a23534650819534660852dc08b7aa36e50e7023ac09362e4dd8566445b1116d4c8c8ba5ad1972066cca2ee88d7944e1193d6159d326aca2eea95c74973c662ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m3216.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨203,
      wordBlock 18 60 0x360cd322e99074bb613686cdd9439214e48d396b4e7923a46936364ed8559035644d5d645891166ca5a4096c2d8c99a5244952065a1b97652624499b2a6c2d2e688baa958d31671a953465c742d8b8b7022de88b7aa350ccda3336c0cdb134d8b93646571116c1d5b532322e8ea065a3396b465af1988766c853540cd59439c693961571d262ca ++
      wordBlock 18 6 0x4ed265da499b48e9a254d3234d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m3216.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨204,
      wordBlock 18 60 0x3620634ce953266c648d358d83359c0a54f197112641d9b110e48539235574c5640d59135656d601d8c0ba342e8f34a3d61976526b5c3965530469420654d198214b62e2de88b7aa350ccda3336c0cdb9439c09362e4dd8558335711166445b1116d4c5b5725ad196bc66cca2d0b8bba23540cd79459d326aca2eea8d51339c693961598765cf1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m3216.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨206,
      wordBlock 18 60 0x94e526a442c6a8b4812d2a4bda235204da1b3a074e9023ad30eba44ed853daa548cd59135656d5d635857162445a4096b4c5ad7232668ed863cd29491254819686e5a8996b26601d989126b4c9b0b66cd22e688d10338409504458111634c8f3ca54d198d30d433368ccdb0336e516c1d8ea065ad19b0766c859b329681d2e8b93961570ce3a2e ++
      wordBlock 18 10 0x9506d63643a695534c8d344ba814c8b9635c5a0b56d02⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m3216.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨210,
      wordBlock 18 57 0x16cd2796b56a446d19ab6664e99956d15744d5d635ad316c2d6d119b9927a655eb4c7ad72b4a9b5326e485b9236e9024e8b9575958d31e9a5ad359362e4d91936664dd8558335b075b1a26e6a9d194769d1db9478235e88dac19ab466b444ed4f1b740ee0cabb32aed1a5a076b446b41d2dd13b84695c3359875b9a278112e044⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m3216.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨211,
      wordBlock 18 60 0x5686d66d259c096a44ad99ad464b90753a66548cd5c64575916b4c76e91dd94786b1e2857ad71eba4ac0bad11bb4c0edd94b8c0ae48dba40ae91abb1913a2e58d31671a6e8b9d5947a689ebacb5652e2ca4d8b936464d999382e5b0756c445b531b0666e6a9d194769d1ea44ac19ad113b51d1b846b41d2e444571d1b8666e689d044b440ee044⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m3216.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨212,
      wordBlock 18 60 0x76d2ddb5b79532b8d1b9a36eda5751d1e195ac35ab66655b455913571915d945807562445b0b56c6476a25e01d786b5e444ac1dab4a9b49d2d6d1b5bc6d903b644edd94b8912e48dbb191634c6e585d59478a36b4d6b8215362e4d91937615b1116d4c6c199b8a976a06d0d1bb111b0a96e206d0f1b540d5c7459875baa9ac11ad4d1b544edc74 ++
      wordBlock 18 7 0x13ac96e525d94b795715a1b6ed25d95b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m3216.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨213,
      wordBlock 18 57 0x15ad15ab29e5ad5a912e08d5a4696b5c6d119b992786b5e9927ad31eb5cad2a6d674b5bc6e01db9235e9a2ad35ae085b9c69362e4d9993761559115c44599116d4c6c199ba81769d1db9478236b066b4346d4f1bb112eccabb4693d61559d1674c6e11ab446b43c6dcd14e1995c7459875b0466e689bbaa74206b046b5346dc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m3216.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨214,
      wordBlock 18 60 0x7652d3cd25686d630259b496cd26ed25db4b76d6de3a2568cd6cca78655e1a5ad99ab7024f6a959135744db2466e649ba896ed85bda26f6a9d48176a25e91a7a656b266ad2a6e6ca59c69e9a5ad346e2cab9c69362e4d91936664e0b958335b075b8a976a05e08db53c6e0cabb46938466c6a9b84676206d503b84695c336e19ad103b544ee102 ++
      wordBlock 18 5 0x13ad14eb25d54b56b45b561⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m3216.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨215,
      wordBlock 18 60 0x6d585d95b5b32ae7024e99956d15734566ca5b191b4a9786b1e2447ac69eb4c7ad71eba4ac0bab4a9af2a6bd12b49d2d303b640ed913b89113a2e58d31b961ad346e71a4dd8558335b1116d4c6c199ba8174651da7476e52b066b444edc44bb4693d61559d1674c6e205ba66741d2d074b540d5c7459d71bbaa74112d103b5346d513b71d2e044 ++
      wordBlock 18 3 0x1d55b6d525d54b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m3216.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨216,
      wordBlock 18 56 0x56b456acaadc4ae5ad5a9116ccaac44ae08db9c0956d15640d66ca5b0b5d44477651e4447ad72bda2b49d2d674b8912e48d5658d634c7440dd59478a35e9a5b5652e71a4dd855644560cd5c44599116d4c6e6a9da7476a05db947a235ea44b444eec444f585681d6c6aad444b846ae444570cd675c6e689bbaab440ee102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m3216.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨217,
      wordBlock 18 60 0x751d1d833ad99ab702bb2353b61563455913571915d6459b29691a5b0b5b3a26e649bb61749d1d91376a25dd9479111e48579235e91a7a64ab302ad2a6dd94b8912e48db9b2ae902ba46aec6458d31671a75651e9a2ad346e71a4d8b936464d99958335b0756c445b531da81b51d2ec444e119b8466e206d503b91113866571d1b866b544edc74 ++
      wordBlock 18 11 0x13ac956b46b7aa5686d66d276d2de54cb9c495a336cea9d394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m3216.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨218,
      wordBlock 18 60 0x5686d6aca796556a445644d595b57345601d59b296c646d119e1ad79235eb4c7ad71eba4ac0bab076ad2a6bdaab59d2d913b8076ec646e586b4d6b8216e71a4d8b936664dd855644571116c446c199b8a9769d1da8176e51e08dac19ab466b4346ec44bb3293d6159d31b0a96e205d881b43c6dcd14e5855c7459875b0466eeaab046b544edc74 ++
      wordBlock 18 2 0x7556dd54b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m3216.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨219,
      wordBlock 18 58 0xb5a26b6a9b99916aca5b32ab666b5912e08db9c0956d15b0b5b2466e649d91377651e9957ac69eb4c7ad72b1aab59d2d6d1b5bc6e6cabb191d1037a695362e4d99937614e0b95644560cd5c44599116c1d5b531da7476a05db9478235ea44b444edd03bb3293d615a075b1aa6e11ae11a4e1995c3359d71b8666eeaad103b71d2e102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m3216.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨220,
      wordBlock 18 60 0x5b34ab489569115a745a9116ccab82353a665640d5d135758d62445ad316c2d6e649d2747a469e9957ad31eb5cac6aab4a9b49d2d303ba4093a2e58d31e9a57aeb2b4d1560cd6c1d6c199b1a26e6a9d194769d1da8176e51e08d7a236b066b444ed4f1b740ee0cabb32aed025a075b1aa6e99ad074b540edd13b84695c336e689e044b544ee044 ++
      wordBlock 18 5 0x15ac97552d5ad16d5853cd2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m3216.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨221,
      wordBlock 18 60 0xbb23532664e99956d155d315d9459b296c646f6a9d44477651e15c786b1e4447ac69eb4c7ad71eba4ac0bab266af44abda2af6aad11bb4c0ed674b8912e48db9b2aed124e8b9634c75651e28db5652e71a4dd8556445b1116d4c6ea05d194769d1db94ac19ad113bb4693d61559d1674c6e99ad074b51115c746eea9d04478112d103b71d2e044 ++
      wordBlock 18 4 0x79531e5adb92b56cca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m3216.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨222,
      wordBlock 18 59 0x1d94b79571e54cb9a356cca6d199d474760cde195ad91956d1571915d94589116c646e649d27478911e4447a469e995ad2a6bdaab5326e48dbb349596358d31d59478a35e9a5ad359362e4d9193761560cd6c1d5b1116d4c6c689b9aaac19ab466b444ed474b53c6dd03b832aeccabb469681d6c6aad444b744ee11a570cd661d6e68ae102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m3216.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨223,
      wordBlock 18 60 0x78532b666ba329302e4e9995244549d156d155bc5574959b2969025a4696b4c6d119b99275205e2447a649eb4c7ad72b4a9ae40ad11bb5326d6d1b8076e302b9236e6caba4693a2e6e8b9e9a2b8b2ae71a4d8b936464dd85382e6e6a9d194769d1db9478236d0d16c2a5b846741d2b446b41d2d0f14e199661d6e199b9a274111d081b4112e044 ++
      wordBlock 18 7 0x15a1b5a991e5ad569115a745a911b466⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m3216.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨238,
      wordBlock 18 60 0x16e5065a58cb5a3ad694346635c1552456f11644c65ad1ad7230a98cbda3a66989126b4c9b34ab266ad2a6bcd2b4912d274b4c0ed6d1b644ee48dba40ae91abb34832ce0d358534c1a69632ce94206608598d32661daf3cadc330d5845394153c4635c1a32a5a339b0766c859b236b066ad19ad0d1b444ee0cabb32ae11a0e68854d1b5346e044 ++
      wordBlock 18 5 0x5b03b60cc6ba4ba076534c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m3216.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨239,
      wordBlock 18 60 0x9ad92d01bba34aec2d1aeb2534c0e3d85b941969632d68eb5a635c9b572e8cabb07438460e35854441921465ad1a408691a1a6486b5c8ce8a5d949921666ca9ad326b5cae11ab902b7192dd94b9b2ae91a14d32b866b5652e71a0ceaa322e968ce621d9b0766c859b236b066b711033a2948ce6285b41d2d444b911039a21565062ca8e8bae044 ++
      wordBlock 18 9 0x5b038c35a614c0eb386ba48c3da36f696d92615c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m3216.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3216 : BetaIrreducible8Modes.m3216.Ranked models[3]! BetaPrefixes.p331 60 90 :=
  (((((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows2
