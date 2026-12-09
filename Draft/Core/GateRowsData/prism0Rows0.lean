module

public import Draft.Core.GateRowsData.prism0Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism0 elementary gate -/

namespace Seven.GateBits.prism0Rows0

def input0 : Chunk := ⟨0,
      wordBlock 18 33 0x14ac0a4644272744465c43a123ae08cc098f306260c0d8503a0a168885c111b084605230148e0a44429151098842632ed68d4ac4e46566f462415cb62976a66272a121aad91c090f16cc⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism0Modes.m4878.check models[4]! input0 = true := by decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 34 0x4e4154da959c158915744461b5a9710e5d919890e635aa1232848eb82330262c098f306205230148e0a44429151098842632ed68d4ac4e46566f462415cb62976a66272a121aad91c090f16cc⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism0Modes.m4716.check models[4]! input1 = true := by decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0xb868b02ccc13331660c5b432660cc18f30d1ce98350d1d43d015030a214430329a14b88539a154d035740d63037440dd5037740e1a468e91a54469891ae085b8a16e685cc11b3846ce91814ac0a464427229bd0ba862ed88d486353d139054e6a54da959b316705624458915744461b5a9710e5d919890e635aa1232848eb82330262c098f3062 ++
      wordBlock 18 7 0x14d91744562c639898eac88b3222e08e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism0Modes.m3258.check models[4]! input2 = true := by decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 43 0x2cc88c998139054e6a5670562455d1119710e5d919890e635aa1232848eb82330262c098f30620098803150118c048c01238088e024440915252b096ac26d6926f44a4652d196c589b9056ed8a4272929ca4da9b4646d486b764760ccd890f66cc⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism0Modes.m3096.check models[4]! input3 = true := by decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0xc5b4316f4c5c5730a9cc2b330cccc3473162cc98f3a60ce98814460540c28460a214428510c0ca6852e214d6854f40d4d0358c0dd5037740e1a469511a62859a91ae285b9a173846ce91814ac0a464427229bd0ba862ed88d486353d139054e6a54da959b316705624458915744461b5a9710e5d919890e635aa1232848eb82330262c098f3062 ++
      wordBlock 18 16 0x9764263a2ab18eac88ab682e119b868ae48eb9a230272c0c570463c198306ccc598316ac⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism0Modes.m9036.check models[4]! input4 = true := by decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 36 0x2ea18d4864e4154da959b31670562455d11186d6a5c4397646624398d6a848eb82330262c098f306205230148e0a44429151098842632ed68d4ac4e46566f462415cb62976a66272a121aad91c090f16cc⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism0Modes.m4662.check models[4]! input5 = true := by decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0xc9bd330a9cc2b330cccc34730f4cc58b3243cc98f5072d41d350d1d43d014460540c28460a214388510a14430315118550318c0ca6853540ce6854e1194d035740e1a468e91a62859a91814ac0a464427229bd0ba862ed88d486353d139054e6a54da959b316705624458915744461b5a9710e5d919890e635aa1232848eb82330262c098f3062 ++
      wordBlock 18 19 0x1d15a86e8a626398e8aac63ab682b1a2b3222cda9b8466e191b868ae1a9b923b1660c5b4316f4c5c572660⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism0Modes.m8874.check models[4]! input6 = true := by decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0xc198316acc5b471715c99833063cc2a730acd09cb5072d41d350d1d43d038460e21454461540c628518c0cd50335a14e6854e11939034f40d5d037440e3a469891a62859a91ae085cc11814ac0a464427229bd0ba862ed88d486353d139054e6a54da959b316705624458915744461b5a9710e5d919890e635aa1232848eb82330262c098f3062 ++
      wordBlock 18 10 0x72d31e14c86e42634ca3222b1a2b3222e08eb8466e11a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism0Modes.m7416.check models[4]! input7 = true := by decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0xb823ae48ec598316d0c5b4716f4c99833063cc3473263d41cb50f40540c28460a21438460e214428510c0c550318a14630329a14d48535a153d035340dd1038691a62469a91ae085cc11814ac0a464427229bd0ba862ed88d486353d139054e6a54da959b316705624458915744461b5a9710e5d919890e635aa1232848eb82330262c098f3062 ++
      wordBlock 18 7 0x22c639898e634cab222ada2ab6a6cc88⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism0Modes.m3042.check models[4]! input8 = true := by decide +kernel

def input9 : Chunk := ⟨0,
      wordBlock 18 60 0xb86a6e48ec1b331660c5b4316f4c998330f4cc98f3a60d434750f40540c28850e21443031540c63032e214d68539a153d035340d63037540ddd038691a54469a91ae285b9a173846ce91814ac0a464427229bd0ba862ed88d486353d139054e6a54da959b316705624458915744461b5a9710e5d919890e635aa1232848eb82330262c098f3062 ++
      wordBlock 18 6 0x8b18e62639ad6aada0ac68acc88⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism0Modes.m2556.check models[4]! input9 = true := by decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 18 34 0x59c15d1119710e6243a123ae08cc098b0263cc18803150118c048c01238088e024440915252b096ac26d6926f44a4652d196c589b9056ed8a4272929ca4da9b4646d486b764760ccd890f66cc⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism0Modes.m936.check models[4]! input10 = true := by decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 18 39 0x139a9624465d919890e635aa1232848ec098b026304c54131a0918c24741223848a9293d0b6ac36a193705526a56d1960445814c60589db1084d6a5a729b10e808ca064681a2bb2230062c033300d1cd980b6855b40e5a46⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism0Modes.m8820.check models[4]! input11 = true := by decide +kernel

def input12 : Chunk := ⟨0,
      wordBlock 18 33 0x166cc97646635a04c54131a0918c24741223848a9293d0b6ac36a193705526a56d1960445814c60589db1084d6a5a729b10e808ca064681a2bb2230062c033300d1cd980b6855b40e5a46⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism0Modes.m6714.check models[4]! input12 = true := by decide +kernel

def input13 : Chunk := ⟨0,
      wordBlock 18 45 0x2674132a4b0a92e2a54af258469631a62565cb1072c69d11a85eb25074951d26159a16b2ac88ab2a6e0a9b86b2e688c0bcb1660c59d33074cc3cb3a6005a201a8809c402d10129804c602c564b959342a4dca94c4693b1a583c962f2946b255ac981d26674⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism0Modes.m4872.check models[4]! input13 = true := by decide +kernel

def input14 : Chunk := ⟨0,
      wordBlock 18 60 0x62441891162455895972c41cb1a74445d11a745661b5a86d7a5c60971d25d5998d6a8488a1232848ea16b2ac88ab2a6e08cb82a6e1acc09830262c098f02f2c59831674cc18b3074cc3c8171006c401b1a0998026740b1804a88132204ca92a564ad592c2a4b8a9343c931ac50bc94af258469631a7744215ac85eb25074951d26159b9a233a60 ++
      wordBlock 18 35 0x1d51099eb2e288ce180bac64e319398559e15ca0e744c9d1749750e634398e16ac23ab266aca0b8266e19ac08571615c5943166ccc1b330e905478287510aaca6f52ea20d4f44e6a54dab536b16710⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism0Modes.m3414.check models[4]! input14 = true := by decide +kernel

def input15 : Chunk := ⟨0,
      wordBlock 18 60 0x5a201a880a44429150b44042621098c4a6013180b1592e564bb5a2ed78d0a9352acd4ac372a5311a4e465391e4ec6960f258bc966f459bd651ac956b25da9976ae6074989ca6275999d014740a2a4431a29a20ba882ebc94d1059c4167ac62565cb1072c69d11a745661a60971825d59a16b2ac88ab2a6e0a9b86b302f2c59831674cc1d330f2 ++
      wordBlock 18 9 0x21b5ea123ab0a9b32a70263c99d33062d41d0148e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism0Modes.m4710.check models[4]! input15 = true := by decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0xc0bcb0423c133b080ec233b141ec517b161ec58b3165ec59831674c5ba716ecc687b1a5ec98d72660c99d33023cc0af302ccc18b3074cc3b330f2ce3a73a60d08af4235d0bcb5074d43c8145e054ac285e0a2d442b510caca6b529dd0d5744e3a54ce9534ad880e62055ca0e745d21a5e86e6a639aa103a8423ab08ee19ac08570223c585730e9 ++
      wordBlock 18 37 0x1d159785665d6397656625a98d8e6395a0e568415a12328595a16b28995a56b2a6b5aa0d6ac35ab222aca9ab2d6ad99ac2a6b1acb3222cca9b803ae019b807ae08cb82a6e1acb8e6ae688c088b0260c098b02ce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism0Modes.m3252.check models[4]! input16 = true := by decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0xb8e16e685b9a22e785c09570260c098b0263c0b5702f2c2347146cc595716d1c5b571a50c99832674cc11b3062cc1d330c6cc34730f2ce11b38c6ce91b3a60ceb1b42f2d41d350d1d43c8146c0a264433229a80baa02eb18d4c63550d38c64e6154d0859c21678572c21cb32744ca1a50971425d4398d0e6385ab266aca0b82671650c59b3306c ++
      wordBlock 18 20 0x941d25c749760e615999d32848ea128e85a3a56b2a6a0aa266ada3ac68ab1acb3222cca9b8232e1a2b86b2e285⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism0Modes.m3252.check models[4]! input17 = true := by decide +kernel

def input18 : Chunk := ⟨0,
      wordBlock 18 60 0x574418915774421b5e8b1823a60941d25474a1232848ea56b2b0a9b32a6e688c098b0263c99d33a60d0bcb5074d43c8a7632ea154cce59c0d894c728d61b959711a85a2ab07b02d1c58ac14a90544028600a468427410a20a6f229d64baa9533c94dac59c69891086d661bac971d28488c0980151a0a1d042a9353c939ac744426359b82233060 ++
      wordBlock 18 8 0xb8267166ccc1b038a9151d0631a29bd54dab⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism0Modes.m1794.check models[4]! input18 = true := by decide +kernel

def input19 : Chunk := ⟨0,
      wordBlock 18 60 0x25ab0975926aa49b5926d689b5e49bd126f549c6927ac4a3c928f54a469291e4b3c92d194b469bb10909ca4274909d643ab90eb24a72929d24bac931d24d59936a64dab936b2dc88d998038a9151d0631a32a20caf239a21171045eb15d1066c419b1a6a565e11a785662c608b5663a60a56b2b0a9ac6b2cc88b32a72660c99d342f2d41d350f2 ++
      wordBlock 18 13 0x2848ec098c04630218008880223809100245494a9252ac95592557896a9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism0Modes.m3090.check models[4]! input19 = true := by decide +kernel

def input20 : Chunk := ⟨0,
      wordBlock 18 48 0x624419b1a7846a8488ac2a6cca9c09832674d0bcb507400c4404620223096ab4b47a4a7500a2003100122005100244094a92556496a925d649aa926d6526f249c6928f24a4692cf24b46a427490eb24a7492eb24c74936b0151a0a1d042a9353c939ac744426359b82233060⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism0Modes.m1632.check models[4]! input20 = true := by decide +kernel

def input21 : Chunk := ⟨0,
      wordBlock 18 49 0xb8a950bc94da9536ad631a59c4167ac624458915625658b1072c41cb1a74445d11a74565dd10856b217ac869821b5a86d7a1d59941d25474971825d5998566635aa1232848ea16b28c88ab222aca9b8232e0a9b86b2e688c098b0263c0bcb0660c59831674cc18b3074cc3cb3a60⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism0Modes.m2469.check models[4]! input21 = true := by decide +kernel

def input22 : Chunk := ⟨0,
      wordBlock 18 60 0xb907ae688c098f02f2c0d8f0423c133b0615c19830815c233b10e9c507b142bc517b162cc58d71660c59d316ecc5c431a1ec697b3029cc0b33062cc1d330a9cc3cb3223cc8af38e9ce980145e054ac285e0a2d442b510caca6b529dd0d5744e3a54ce9534ad880e62055ca0e745d21a5e86e6a639aa103a8423ab08ee19ac08570223c585730e9 ++
      wordBlock 18 35 0x167ac72c41d11174565dd1087566507494e565474971825d639764261599866a625a98d6a636398e566a5e9ae6a8395a16b2880ea26568c88aa2d6ac60ab222aca9b8232e0a9b846ae1acb8e6ae40e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism0Modes.m9030.check models[4]! input22 = true := by decide +kernel

def input23 : Chunk := ⟨1,
      wordBlock 18 60 0xb82a6e11ab868ae1acb8a16e385b9a16e688b9e170262c098f02d5c0bcb0650c198308d1c41b310d1c51b316d0c5b571710c69433062cc1d330a9cc34730f2ce11b38c6ce91b3a60ceb18146c0a264433229a80baa02eb18d4c63550d38c64e6154d0859c21678572c21cb32744ca1a50971425d4398d0e6385ab266aca0b82671650c59b3306c ++
      wordBlock 18 26 0x35219670562c21d15977441dd4385eb21d59973465d8398566624398d6a63a299d326785a0e8a848ca16b28c88a3282a6a0aa266ada0ab68ee08c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism0Modes.m9030.check models[4]! input23 = true := by decide +kernel

def input24 : Chunk := ⟨0,
      wordBlock 18 60 0x5a201a880a44429150b44042621098c4a6013180b1592e564bb5a2ed78d0a9352acd4ac372a5311a4e465391e4ec6960f258bc966f459bd651ac956b25da9976ae6074989ca6275999d014740a2a4431a29a20ba882ebc94d1059c4167ac62565cb1072c69d11a745661a60971825d59a16b2ac88ab2a6e0a9b86b302f2c59831674cc1d330f2 ++
      wordBlock 18 15 0x31474355d138e998e16639a624561b5e941d25474a123ae688c098f3a6005230148e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism0Modes.m4656.check models[4]! input24 = true := by decide +kernel

def input25 : Chunk := ⟨0,
      wordBlock 18 60 0xb8666e41eb9a230262c098f02cec0d8f04cec18570660c205708cec43a7142bc517b161ec58b3165ec5ba716ecc5c431a1ec697b3022cc0a7302bcc0b33062cc2a730eccc8af38e9ce980145e054ac285e0a2d442b510caca6b529dd0d5744e3a54ce9534ad880e62055ca0e745d21a5e86e6a639aa103a8423ab08ee19ac08570223c585730e9 ++
      wordBlock 18 35 0x1cb2b74445dd1086eb21d59941d25c74976425d9598566619a9896a625e9a97a6b9aa088e8395a1232848ea133a8995a3222a6b5aa2d6ac19ab0d6ac60ab2d6ad99ab66ae00cb8066e01ab8232e11a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism0Modes.m7572.check models[4]! input25 = true := by decide +kernel

def input26 : Chunk := ⟨1,
      wordBlock 18 60 0xb8216e08cb846ae185b8a16e385b9a16e688b9e170255c09830262c098f02d5c198308d1c41b310d1c51b316d0c5b4716d5c5c431a50cc11b3062cc2a730c6ce11b38c6ce91b3a60ceb18146c0a264433229a80baa02eb18d4c63550d38c64e6154d0859c21678572c21cb32744ca1a50971425d4398d0e6385ab266aca0b82671650c59b3306c ++
      wordBlock 18 29 0x18b1070531d1037750e1d5994e165c74973465d8397616614c98566624698a16635a98e0e674c9a91a83a2a123284a0a128e85a3a3282a1a2a9a82a899ab68aada3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism0Modes.m7572.check models[4]! input26 = true := by decide +kernel

def input27 : Chunk := ⟨0,
      wordBlock 18 60 0xb9a230260c098b02cec0bcb04cec18570660c205708cec43a7141ec517b161ec58b31635c597b1660c59d316e9c5bb31a1ecc08b3023cc0af302ccc18b3074cc3b330f2cc88f322bce980145e054ac285e0a2d442b510caca6b529dd0d5744e3a54ce9534ad880e62055ca0e745d21a5e86e6a639aa103a8423ab08ee19ac08570223c585730e9 ++
      wordBlock 18 34 0x72c41cb2b74565dd1086e425074951d25d63976425d9598566636398e566a5ea0e56848ca165685aca26568c88aa2d6ac19ab0aeac35ab222acb5ab666e019b807ae08cb82a6e1acb903ae41e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism0Modes.m3198.check models[4]! input27 = true := by decide +kernel

def input28 : Chunk := ⟨1,
      wordBlock 18 60 0xab68ee085b868ae1acb8a16e685b9a22e785c09570260c098b0263c0b5702f2c19430660c2347106cc4347146cc595716d1c5b573046cc18b3074cc31b30d1cc3cb3846ce91b3a60ceb18146c0a264433229a80baa02eb18d4c63550d38c64e6154d0859c21678572c21cb32744ca1a50971425d4398d0e6385ab266aca0b82671650c59b3306c ++
      wordBlock 18 14 0x7740e1b5a86e8a615998e8a83a2a123285a3a16b28ca0a8266a1a2aa266ada2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism0Modes.m3198.check models[4]! input28 = true := by decide +kernel

def input29 : Chunk := ⟨0,
      wordBlock 18 60 0x86d7a848ea3222aca9b8232e0a9b86b30262c098f0660c59831674cc18b3074cc3c810a9044682074084684074102a4a2f234bc935ac516b1871075c4219599a5668a88baa230c60cf180171006c401b1a0998026740b1804a88132204ca92a564ad592c2a4b8a9343c931ac50bc94af258469631a7744215ac85eb25074951d26159b9a233a60 ++
      wordBlock 18 18 0x355d138e94e6165d4398e16639aab08eac99ab2831615c5943166c29bd54dab624558b1072c69d11a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism0Modes.m2712.check models[4]! input29 = true := by decide +kernel

def groups : List ChunkGroup := [⟨prism0Modes.m4878,[input0]⟩,⟨prism0Modes.m4716,[input1]⟩,⟨prism0Modes.m3258,[input2]⟩,⟨prism0Modes.m3096,[input3]⟩,⟨prism0Modes.m9036,[input4]⟩,⟨prism0Modes.m4662,[input5]⟩,⟨prism0Modes.m8874,[input6]⟩,⟨prism0Modes.m7416,[input7]⟩,⟨prism0Modes.m3042,[input8]⟩,⟨prism0Modes.m2556,[input9]⟩,⟨prism0Modes.m936,[input10]⟩,⟨prism0Modes.m8820,[input11]⟩,⟨prism0Modes.m6714,[input12]⟩,⟨prism0Modes.m4872,[input13]⟩,⟨prism0Modes.m3414,[input14]⟩,⟨prism0Modes.m4710,[input15]⟩,⟨prism0Modes.m3252,[input16]⟩,⟨prism0Modes.m3252,[input17]⟩,⟨prism0Modes.m1794,[input18]⟩,⟨prism0Modes.m3090,[input19]⟩,⟨prism0Modes.m1632,[input20]⟩,⟨prism0Modes.m2469,[input21]⟩,⟨prism0Modes.m9030,[input22]⟩,⟨prism0Modes.m9030,[input23]⟩,⟨prism0Modes.m4656,[input24]⟩,⟨prism0Modes.m7572,[input25]⟩,⟨prism0Modes.m7572,[input26]⟩,⟨prism0Modes.m3198,[input27]⟩,⟨prism0Modes.m3198,[input28]⟩,⟨prism0Modes.m2712,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[4]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span4878 : prism0Modes.m4878.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span4716 : prism0Modes.m4716.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span3258 : prism0Modes.m3258.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span3096 : prism0Modes.m3096.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span9036 : prism0Modes.m9036.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span4662 : prism0Modes.m4662.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span8874 : prism0Modes.m8874.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span7416 : prism0Modes.m7416.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span3042 : prism0Modes.m3042.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span2556 : prism0Modes.m2556.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span936 : prism0Modes.m936.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span8820 : prism0Modes.m8820.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span6714 : prism0Modes.m6714.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span4872 : prism0Modes.m4872.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span3414 : prism0Modes.m3414.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span4710 : prism0Modes.m4710.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span3252 : prism0Modes.m3252.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span1794 : prism0Modes.m1794.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span3090 : prism0Modes.m3090.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span1632 : prism0Modes.m1632.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span2469 : prism0Modes.m2469.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span9030 : prism0Modes.m9030.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span4656 : prism0Modes.m4656.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span7572 : prism0Modes.m7572.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span3198 : prism0Modes.m3198.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span2712 : prism0Modes.m2712.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism0Rows0
