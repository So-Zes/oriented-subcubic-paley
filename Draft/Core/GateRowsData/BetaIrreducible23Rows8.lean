module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible23Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible23Rows8

def input0 : Chunk := ⟨216,
      wordBlock 18 60 0xaf6953d256c6d6b4054ddc5da5c76a72e58d4f195581b5640d69026c6b5b880782b5e1ad7a102b505af196d11bb719168da5b5a96d6c6e009d89076931e802b46cedc94bb489394255d455813571515d5459829b9827660de05d78275eb8c7ae72b4c1ad3a6bce2af4aae05db94353d625a069695a6ee85d993b7352e445b94153802746cebd22 ++
      wordBlock 18 1 0x2b485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible23Modes.m1072.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨217,
      wordBlock 18 60 0xbb4a937494f19559035656d66ca5a409b1ad6ed85d07676a31dba4782b5e1ad7a101e8807a20de9027aa2eb076ac3dab445ad206b500af196d076b43dad11bb5102dcd2b744add94b9322e5004f489da4cbb4893c6a55d4557715654d5c546ea85e09d78675eb8c7ae72b06ead4a6bce2af3aad133b715138425a109d883ad405664a7624dea4c ++
      wordBlock 18 12 0xb417956d67ad2db1b5b437936564ddc53d2a76971db9cb9302ecea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible23Modes.m1072.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨218,
      wordBlock 18 60 0xad606bce5b942536364f0b556365640d59135656d5d945b0b5b9926ed85d91376a2ddba478075e0ad7ad31eb5cad206b4a9ad402b5a9af68ad11bb5206d4c9b7652e01db846ee485b9236e50055ec568da5b5b1bb21ad006d401b901539425584559435a509b9826ea85d0b37ae32b4c1af38ad1334f589674a6ee85d883ad406dcd4b93353d6a ++
      wordBlock 18 15 0x1d01eb40793731b84ad69037a40d37b1b4379377155859660959e29ba2176e71ea99⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible23Modes.m1072.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨219,
      wordBlock 18 60 0x6c0d5db5c4f495b1b5b437937714f096ec6abb4b5581b5640d591359b29b076740cde1ad7a069e840ac1dab0f6ad416d076b446ed500b744add94b9102ec624d9396d6a6e009d8037a00abd25b46cee448bb48957515604d5d547a609e99a7ae31eb9cac1bab4c1ad3a6bce2b94353d625a069bba17664de842b735138025600d664a5a00abd22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible23Modes.m1072.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨220,
      wordBlock 18 60 0x4ddd93c25b816ee19db9636ed2d4d8d95d645a10d69025a4696c2d6c1d9bb6176649e1ad7aa25ea8b7ad31eb5cad2a6bc64af68abdaab446edd12bb191364e4f4893d6c5b5b1b80276931e8027a92ebd25b46ceed224f08958135614d59435654d5c1459829b06e6e609baa17660de19db94353c2a7610dd8837664eb5014e0095803746cdd893 ++
      wordBlock 18 6 0xb466db036af695b1b5ad0153656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible23Modes.m1072.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨221,
      wordBlock 18 60 0x76e72b581b416ee19dbb3a9363655bc5581b5a06d6c2c6c1d9b0ad6c6b5b8806e649bb6176a31e1adad102bc64af196bda2af6aad033b5326dc64b7652e485bb195364e5a00d68da5b5a9b16e7600dd89076931ea4bb725157715604d58535650d595357051e09d7a609e99a7a971eb8cad306b4e94f589584359d29bba17aa32dcd4b9116e44d ++
      wordBlock 18 6 0xad216bda56c6d537764e3096c24⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible23Modes.m1072.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨222,
      wordBlock 18 60 0x6c6d6d0de4d8393c256c2d9da5cb9636ecedbb4b536364f19556365606d59035a4096c656c6b5b84076e91e0ad786b6b0f6ad416bc65af68ad11bb7192dd94bb3553d227600dd89076931e802ad006d1b3b7252ed225604d5c5459829baa178175e09d7a609e99a7aa71eb8cad306bd2ab5306e4c5b94353c2a558c5b0ae7664ee4cd5a009ea4c ++
      wordBlock 18 1 0x13d25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible23Modes.m1072.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨223,
      wordBlock 18 60 0x6e885d81376972b136af396ed2a4d8d9374e5606d595b57591681b5a56d6c2d5b591b076740cdda89782b5e8407a409e91a7a871ea647aa26b0f6ad206d0f6b5402dd12b9216e48dbb3553d224f5b168036c5b9d80376932b401b9122ed225604d5853570515d546c1b9baa17614eb12ead306bc6aaf3aae4c5558c568426e10ae4cd5992abd22 ++
      wordBlock 18 6 0x7ad2ed11eb437937764f095b0b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible23Modes.m1072.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨238,
      wordBlock 18 60 0xb816eecedbb4b452741644c648d8f2b6528694bda5a1c96a266a899ad326c2d9b2b6b0f6ad206b505af68ad11bb7192dd12b8076e485bb1926a4caf496d1b3b9016ed220cb1833460d3a4398214d10537415304595318d1064c519614658d1a66a32a68cb9a3a218eb863c22970526a0cac1bab4c1af4aadc54b94345993193365234b93363206 ++
      wordBlock 18 7 0x585baf696d0de0cdd8599b8cadad05b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible23Modes.m1072.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨239,
      wordBlock 18 60 0x1a50e3ca59a82e6ceab416eeceabb4a8326618e923cad949125280976526a1b9ad326cac9b2b6b076ac3dab445b7652e48dbb192ecd20cc9853b01913468d894ed2dc94bb48832c60cd1838c214dd053841650c595318d10638419614658d1a30a32268cb9a3cea970526a0c9aa72b06eac4badc54b81766284af18ae4458c81a520497252bd22 ++
      wordBlock 18 4 0xc9da6dad0cdd852c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible23Modes.m1072.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨240,
      wordBlock 18 59 0x2e12b8f696b075af696d0de8cad833a41640c595b18e923236948da6a8b9b0b66cadad116b481af196d11bb5102e11bb9216e4c914ec0644d9481a6ad99b256b401b7252e4050cb1834e90d50453841550459531931465851963632268ca9a32e68e8863aa18eb86b0eead4a6d133b715064cd94a12b501b9334356914ed25c94b8376e44d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible23Modes.m1072.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨241,
      wordBlock 18 60 0x97552ec6abb3b6ed2a1552468428ee863da28f6aa528694bc25a1996a265d949ad726cadac1dab0f6ad102b4a9b41dad440b744add94b8076e485b9236e4c9bb18a3d6a9481a53b49b256b401b9016e448bb48832e60d504358114b10534414e1055811a30869821a66a32268ca9a32c6ac4babce20d6a452f4193365cd4b933435698c81abd22 ++
      wordBlock 18 7 0x2d01eaf296d05e0c9da6daab447ad0de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible23Modes.m1072.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨242,
      wordBlock 18 60 0xaf14adc52bb14aec6abb4b455491640c59131656c65481952468421a56232468c99a5a1b96a265a8b9734a6a1b9aa266a8b9b0b6b076ac3dab481ad2a6d033b41dad0f6b446ed440b734add12b8076e4c8bb18835681624ed1b3b9016ed220cb1832e60d50439821654c598319614658d1a308699a8cb1a3aa18f08a3ceaac1bae50daf18abd22 ++
      wordBlock 18 18 0xb417832768f69652469ad2ebda5b4378358514dc069438f04a52c69688e5a9b9704a6a9b9b08a6cea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible23Modes.m1072.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨243,
      wordBlock 18 60 0xb416ee05bb9422ecea18e9232368ca023ba1968725a8b98a026a1b9aa2e6b5cac1dab500af68ad033b446ed481b5326dc64b846eec648f5aa5ad90d304354114b10537414e1059431654c63841a30869421a608699a8ea863ae18f3aa52c498b126a0cac1bab4e9ad4a6bce2af3aad133b7150336697352b501b5406dcd40d5a468da8c81a5204 ++
      wordBlock 18 12 0xb81aee12b0c9d868439b6aa6a4b9b5a833760d62455899a82eb509⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible23Modes.m1072.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨244,
      wordBlock 18 60 0xad216bda58f0963ca59b3aa3ba194a025a1b9a86e6cadad116bc65b40ced440b7192e01db9236ec64bb19453b0191363d6a94ed25adc9a9326c95af496dc94b901434c10d50435810e30852c414d1053741660c658d1a30869421a608699a8eb863c228f38a52b494b12b4c1af38abceab44cedc54b943435a91664e6a8cb94165c94af48ae44d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible23Modes.m1072.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨245,
      wordBlock 18 60 0x9b3aaeceabb4a8595b18e9065491a56e524494bc25a8b96a325d949aa2e6cadac1dab0f6ad116b481af196d0f6b446ed440b734ae485b9322ec640cc9853b09a9326c95b7252ed220cb1835410e30853841650c595318e1065851a30a32e68ea863cea9aa72b06eac3babceaaf4aadc54b817652849aa32bc62b9114356914ed25c94af48ae44d ++
      wordBlock 18 8 0xb417832768f6966dadb437835851a50e6384⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible23Modes.m1072.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨246,
      wordBlock 18 60 0x8f68a5236976526a199aa2e6b5c9b0b66cadad2a6bcd2af68abdaab446ed481b5326dd94b8076e11bb9236e4c9b940035681624e520694ed25adc9b256b401b5006e4050cb9835410d60452c414dd053841650c595318e1068c21a50869828ca9a32c68eb863ce294b12b4c1b44cee4c50d6a464cd1a56a5cd49ab32d501b7350356914ed068da ++
      wordBlock 18 12 0xac2dabca5b84ae6daabb68855898cada5a9bb8276eced8c8da3ba1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible23Modes.m1072.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨247,
      wordBlock 18 60 0x94e125d5498e126c22bb1aaeceabb4b455491634068428c91a32668ee865a1b9a86e6b4c9ad72b076ac3dab440b40ced076b446ed440b5326dd12bb18aed158f5aa53b4af496e405b9122ed250cb9835410d60452c414d1053741560465851963468c21a508699a8cb1ab06ead306b4e9af38ae50d0d6a459938f0aa5cd4b7352e11d9ab72bd22 ++
      wordBlock 18 5 0x26b8bb41783276af6966d6a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible23Modes.m1072.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨248,
      wordBlock 18 60 0xc9983481149d058831640c59131656c62448c8da32468ca023a898f68a5244968725a899aa266a8b9ad326c2dac1dab481ad2a6bda2af6aad033b446ed481b7192dd12bb192ed151624e6a4caf496d1b3b901433460e60853741550459531660c658d1a608699a8c89a3aa18f08a5c149a832b06eb7152e50d1664e5234ad406e11d0d5a63206 ++
      wordBlock 18 17 0x25b9bb81ac32761a10e3da596e8e6b4b9b6566dadaf6966a4b0cdd86943b416ee05bbb4b43246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible23Modes.m1072.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨249,
      wordBlock 18 60 0x9b6b6b485af6963c958ca823ca59a82e6ceab416eecea1664065ad8c8da3ba194a026a1b9b2b6b076af196bda2b5102e48dbb192ec65bb35053b0191363d6a96b726c95b725034c10d50435810e30852c414e1054c11650c59531961468c21a508699a8c89a3ae18f38a6a0c9aa72b4c1b715035a914bd25234b41cedcd4b9116520497252e44d ++
      wordBlock 18 2 0xac6d43276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible23Modes.m1072.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨250,
      wordBlock 18 60 0x1491059031664864458c8da32f68f2b65a1b96a325d949b0b66cac9b2b6b481ad416bc65af68ad11bb7192ec64bb19453b019136520696b666c95af496d401b7252e405bb48832c60cb9834e90e60854c119614658d1a66a32a68ea863ae18f08ab4c1ad3a6bd2ab44cedc54b943459931933652849aa32e445b9336e50514ed25c94b8376e44d ++
      wordBlock 18 4 0x8f696d0de0d61632b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible23Modes.m1072.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨251,
      wordBlock 18 60 0x9b296d05bbb1aaed2a0cc1852741610c648d1a10869021a468695b8f2b6528694bc25a1c96a265cd29aa266b4c9b0b66cadac1dab0f6ad102d0f6b5102d4c9b744ae01db9216e48db9326e50096b666c95b9016e4480cb9833460d3a4534414dd059538cb1a3a218ea863ae19a832b12eaf38abceab715064cd948d2d073b9336320694812bd22 ++
      wordBlock 18 11 0x585baf2945306b447a3c95b4378337614b1858538cada6a0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible23Modes.m1072.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨294,
      wordBlock 18 57 0x1b1b5b437b616b6c1d9e1ad7a10eb076ac3dad11bb744ae4c9bb1933364cdc4b511bd456f5631d5b475712d82b5b16e7600dda4c7a009ea4bad006bd25b46ced401b9016ed22cc81b3691d481356966e609baa17a609e99aac1bab4e9b5306dc54d44cf5374d5ac7609dd9c29b0ae7610dd993b9336e505cca1b33667a932bd22⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible23Modes.m1072.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨295,
      wordBlock 18 60 0xaf695b1b57a00f616b76971da9c76e72b136b416edc14b9616e58dbb4ab32c6ccb99b07676e91e0ad786b6b0f6ad116bc65b40ced0f6b7653515bd4c035712d9b29b16e7600dd89076931ea4bbb48b3206d481362046c1b9d85378275e19d7a169eb8cac3bab12eaf1aabce2b71533346d45cf5344d8d13670a7aa32e445d4a1362847a932bd22 ++
      wordBlock 18 1 0x2b485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible23Modes.m1072.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨297,
      wordBlock 18 60 0xd491b56d6b437ab581bb1aaecedcddc752c4d4cc1b0766ed85dba4782b5e9027ad32b076ac3dad076b43dad4c9b5402dd94bb3575286d5c5b60add8d9366caad006d401b9016e448bb48b3691d5a5b664a6c1b9b9826ea85e09d7a609e99a7ae31eb9cad3a6bce2af3aae4c5d4d135374d5d47670a6e109e842b73533286ccc1b674accc9b5691 ++
      wordBlock 18 1 0x1db5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible23Modes.m1072.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨301,
      wordBlock 18 60 0xb9616eceabb4ab32c6cdac73771d426db0766ed85dba4786b5e8837aa2eb0f6ad116bc65b43dadd94bb34b3712d446f515bd4c035306d5c5b5749d856f6300d9b2b674976932ed22cda45b06e6ea85e19d7a169eb8cac1bab0eeaf38abceab44cedc54d45cf5731d5d475771d9c29b8427a109ea8cad406bc62b54075284d8a11d893b91373326 ++
      wordBlock 18 5 0x1b1b5b437b616b76971db9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible23Modes.m1072.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨302,
      wordBlock 18 60 0xd481b616b7650dd9537a50ab581bb3b736b6cdcc73771d4b11bb617644dda8b782b5e95a7ad32b0f6ad0a6bda2b43dad11bb7652e01db9237368ecdc47515bd846f6280d9a2766ca6ec86b401b90173206ccc833691d5a5b60dd6e609baa1742cde9827ae32b4c1ad3a6bce2af3aae4c5cca9b5133d5d4763446ee85d883b5406dcd4d5c47674a ++
      wordBlock 18 4 0xb4079e9037ad2f602d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible23Modes.m1072.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨304,
      wordBlock 18 60 0x6c0dabda5ad017616bb9036e58dbb4b736b1d426f57566c1d9bb61786b5e8437aa2eb076af0aabda2b446edd12b8076ec64ccd933712d446f515bd80776280d8d9367496c5b9b80276931e8027a92ebd25b46ceed22cc81b3691d4811d8537660de19d7a669ea5cb7152e50dd42cf5731d5dc7670a7610dd8837664eb501ccd99d8937a933316e ++
      wordBlock 18 1 0x2d19b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible23Modes.m1072.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨308,
      wordBlock 18 60 0x9a82e6cedcdadb3776d84b7660a149d0648519236527494a1a5a1c96b266a899b0b66cadcc99b3712d446f515bd4d935712d8077615b96b666a4c9b2573691d481356960cb9834c10d3a439821530459531660c634419314658d1a608699a8cb1a32e68e8863aa18f08a5c14cca9b3346d44cf5374d5ac7670a0cd9859931933730ae8c81a5204⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible23Modes.m1072.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨309,
      wordBlock 18 57 0x3602b9b6b7511ed85ac69439a82c33a40e34868428c8da32f68f2b65a1c976526caccc2b73266ccd935033d456f5300d856f66ca0cc9853b01913468d89a9326c95d48136204d992832c60cb9838c214e1059431654c638419614658d1a30a32268f38a3cea970533346d4ad35374d9c283366ccc1868da8c81a5204972533326⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible23Modes.m1072.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1072 : BetaIrreducible23Modes.m1072.Ranked models[3]! BetaPrefixes.p331 80 110 :=
  (((((ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible23Rows8
