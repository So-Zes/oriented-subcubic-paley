module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1 elementary gate -/

namespace Seven.GateBits.prism1Rows6

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x9491a527494d1a5394971166b83a308a8d93a36528da2a464e9c1ca70aaa01aa80c6a0b3ab0d2b429ad686b5a9af212c0aeb10c6c5a9b820ee41db920ee484b9232e48db9607060ac1b3706d1c1b53101cc40a71053c4177162ac88733242cc9173262ccb134073d0337462ad4b5352f4d58c4aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 10 0x704b9d9427ac061b93871762a738cd9a3c628f58a5242⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1Modes.m850.check models[5]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x8352a1d94876aa33608cea23c6594dc2567298d7a6b4b9ad666b99a1e868c0aa369690aea70b29caca807aa033a827aa3a0ab0cabc2aaf2b2c08bb02bac1abb10c6e41db9222e88bc0b5306d6c407b106bc58ab18d0c81972073c8bc33065cc98332e0d03d7462ad19cb52d4d4bc35632d59c818ab08c7844752d58168c8760ca5390b9067322c ++
      wordBlock 18 7 0x1aa1c6ac65c548760cde9587ac660ba1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1Modes.m364.check models[5]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x8ae8633668f1163d629491a527494d1a539495e465c45991166b5ca16868791a308a8c8da36528da2a42ba9193a70729c2aa8076a033a829ab5a9af212c0aeb10a6c431b820ee48dc0b53060ac18470accc40771629c58ab181ac88d3322eccb134073d18a74631d48d352d4d4bd35631d5908aaf435a193d0551ea58b118756a6a43a32330662 ++
      wordBlock 18 12 0x710c5d10574419d91376509e95a7a871eb0182e4e1ba9876aa2366⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1Modes.m364.check models[5]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 44 0x704ba1c6aa82cf105d25ab89ad449e852d1d6e0aa4a73b50c7621c0cab8587319474874a31ab8c74a433511cd447475911d660a9a11d6a871e94a7a8720ba18352a2a738ae8690aea7072b5a1af0aac0aeb10c72073c88734073d18ab4631d4b535631⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1Modes.m202.check models[5]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 41 0x129c094c4486a29584b7614dcb9494a526a96cca76cc612d484d725b949b572a51dbb02aec9cc4abb3621cd9a842ae62529ca31c0b5012ae0947448732dab937a15b475c82a72529da31969ce6d4aa90c6a5a1bb073121cc4b53362a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1Modes.m6628.check models[5]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 42 0x9690e808bbb2330065cd988a4f129584daf14dea948ca526a9c83376851db3184d7213949b572a41dbb02b122ecd885894aa168702d404ab8251d121ccb6ae36b5137a15b475c82a72529da31969ce6d4aa90c6a5a1bb073121cc4b53362a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1Modes.m310.check models[5]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 40 0x293c4daf14dea949aa5b329c83376851db3184d7213949b572a41dbb02aec9cc48bb362105474287310ab9894aa168702d404ab8251d121ccb6ae36b5137a15b475c82a72529da31969ce6d4aa90c6a5a1bb073121cc4b53362a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1Modes.m148.check models[5]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 40 0x4747158f368575eb1c8a98633aea46babcaad03cf4671d59c4ab612d584d6f14f6a946ca51bc568ca62d85c02e700cdd8338765253949ad728d94a80cee41dc1b2b101dcc8b818aa08c7044712abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1Modes.m130.check models[5]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 20 0x758c6aa31aae87064ac43771cd4cf0a8a2dc2cdb8d2944d48545b159375872171daa196a966ce684aa2a531cdd⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1Modes.m1222.check models[5]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 44 0x4f4966a4bb9007320431db8e4dd4737559b35a3756adc665a9ab218312a2bb38cdba3d6a94ece57b1a7252c5b1c8377464a061a8229c114c4aa9c2aacd472e51cc58a14871768c0aa3053060ac1884aadc51ec58b21705ba1d6aa3252a1b3c192b10dd⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1Modes.m1060.check models[5]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 19 0x1c16e9a52aa1b3aae86ea1cc192b10ddc73533c2a28b70b36e34a513521516c564dd61c86196a966ce8a94⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1Modes.m574.check models[5]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 46 0x2d5a0d6964f49568d894ec26a4bb900732042ac84b521506cd464a51db9684a5ab71c1b3845ba1c9494a5257b19ab728c4ac45b8186a08a7045312aacd472e628518a21704ba1c5da302a8c14a82cf060ac4174aadc51ec58b21705ba1d6aa3252a1b3c192b10dd⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1Modes.m6838.check models[5]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 51 0x314ddc5b75d214ba02b342135a193d05a3231d831a1e86a1a1b907302d4c4353322a0624c232611134b56835a593d255a361d80294ec26a4bb900568dd705aa53b3061a8229c114c4aa9c2aacd472e51cc58a14628861c5d871aa8c0aa3050aadc51ec58b21705ba1d6aa3252a1b3c192b10dd⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1Modes.m1006.check models[5]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 18 0x9a52aa1b3aae86ea1cc192b10ddcf0a8a2dc34a513521516c5872171dba196a966ce8a94aaecf0c4a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1Modes.m520.check models[5]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 46 0xa7073462ad58c48a9431db8e4dd3ab7107214737557b1566cd916e6ac860c4a8aece336e8f5aa9c94b06cf20ddd1928186a08a70aa9c2aacd472e51cc58a1462885c12e871761c6aa302a8c14a82cf060ac1887105d51ec58b21705ba1d6aa3252a1b3c192b10dd⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1Modes.m358.check models[5]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 20 0x705b9c94a969ce8c94a86cea5a1bb07310ddc4b53362a09484484a29374da944dc8549b35b376136e96ece6c4a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1Modes.m304.check models[5]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 46 0x35a193d059a90cb56135bc546f15a3298d4a760ce1d5c876aa5394a1686e41dc2b5018932d5a0d6964f49568d87600a53b09a92ee401cc810186a08a7045312aacd472e704ba1c5d871aa8c0aa82cf0621c4174aadc51ec58b21705ba1d6aa3252a1b3c192b10dd⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1Modes.m286.check models[5]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 26 0x2cab0d28434b5135014d685651961c59874e61d89c74e961ca68429a52a8b91a2e8eaba3baa330c65c33330cd5718a9d631aa872ea1cc70733c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1Modes.m9236.check models[5]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 60 0x5ab316b19634558d626ac65c11676109d9627ac661cac873563c428f58a528494b52534e959ca57919ab326b91a1e4687a1a32b28d15a72b2bcacb96870672c1d3b0a63c2b333284ccb333465d19cb52d42a8c4d631518a9aa317a8721c1ca30aa9c1ca8872bc2ab10c7182ac8873462ad18c58b1170539d832a3232a1a3b90670662c4357322c ++
      wordBlock 18 2 0x19465694a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1Modes.m9074.check models[5]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 60 0x76455d9167a52a1cac873562ba38f58a527294a1252d4959ca6a199aa2e6acca1e468c8ba368e9caca80caa1a1af2b2c08bb923b0665c1a3b06d5c298f1019c81973242cc98b3263cc9974672d59c8aa1c2a8c5462a6a8c5c02a710c5d831870729c2aa8072a031af0aae41cc60ab462ad58c58b1170539d832a3232a1a3b90670662c4357322c ++
      wordBlock 18 3 0x16b19700b1d901⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1Modes.m7616.check models[5]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 60 0x63455ab197a52a1c658756a3c428f1965242949ca534e9590a56729a90e6ba19ae8e868ea322e8caca3646a032ad686e48cb96470a63c40673262cc99732cccd1974672d4b535642660a9aa31700c5c431760c5ea1ca70729c2aa8072a031a8872c431b90730631c4073182ac8873462ad18c58b1170539d832a3232a1a3b90670662c4357322c ++
      wordBlock 18 1 0x169a3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1Modes.m3242.check models[5]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 24 0x4454206310238b2ac34a10d2d44d40535a159405874e61d89d716961ca694aa2a328ba3baa130cd5cf109c631aa8c71c1cc70ab3c2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1Modes.m2756.check models[5]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 38 0xd40458721a22c8a8c31d390791433551cd547455570155c5957916445591166ac65e94a7ac660a6382e460c658352a2a638ae862ba38f10a3c62a72b2b5a1af0b2c08bc818f46726a8729c2ab10c7221cb9067322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1Modes.m7454.check models[5]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 38 0x22b30c74e3ab310791434551d1555c59911682e8e0c658ae863c65ad686c08bc819752d4d59c9bc2ab58c76a1c660a9aa1c6a8c5ea1ca70aabc2ab10c7221cd18ab4631d58c58b1170539d832a3232a1a3b9067322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1Modes.m1136.check models[5]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 29 0x1d0d5b853b31a394a1252d4518c61c2a62c45c14e760ca8c8ca868ee419c198b10d5cc8b0aa632d194d6724f2b1468e5a22d8ad4874566b19c1e84182a088704431⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1Modes.m13394.check models[5]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 60 0x35e453c424f3313d6251c65474e5a109694a628b18a6370459d1167652a1c42871ca1cd58756a528494b52534e95e465c729aa126acc9ae466ba3a30ca8caca3456a08bb822ee5a1ba22f02d4c18670672c41971619ccb3332d42a8c4d6314f0a9462a628718a31710c68c1ca8873062ac60a98b1170539d832a3232a1a3b90670662c4357322c ++
      wordBlock 18 9 0x33a6311a38ab192ae8cb5012d684baac35c04d762⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1Modes.m9020.check models[5]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 27 0x26accc445b32ac2a8c54631870a9c14ea868ee419c4357322c2a98cb465359c93cac51a39688b62b318ad48745653169ac668d62c1e44182a088704431⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1Modes.m13232.check models[5]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 60 0x55e45894a6ac65d9157a52a0d628ae8e3c428f196527294a1252d49a8666a8b9ab3285a1a322e8d15a72b2a032ad686bcacb022ee08ec1a3b0716c43531116cc1973242cc98f3265d19cb5632d5908aa31518a9982a6a871c031728c61c1ca7072a031af0aac431c4073102ac58ab221cd18a98b1170539d832a3232a1a3b90670662c4357322c ++
      wordBlock 18 2 0x4e68d5701⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1Modes.m7400.check models[5]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 55 0x32ac161c865191a22cd7163aa1139a34f1953d6255c0568425a5296acc63455ab1974c59e94a82e8e1cac8ae8e3c4294a1252d4959ca6acca1a3a8791af2b30accc818f2065cc18f4672d59c8aa1c358c53c2a660a9ea1c870729c2aa8872bc2ab10c7182ad18a98b1170539d832a3232a1a3b90670662c4357322c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1Modes.m6914.check models[5]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 17 0x1c94a87456a5a1c4870a4652d909488b5b21180d576b52131696c06814ebb52b01a3090c4482a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1Modes.m13178.check models[5]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1Modes.m850,[input0]⟩,⟨prism1Modes.m364,[input1]⟩,⟨prism1Modes.m364,[input2]⟩,⟨prism1Modes.m202,[input3]⟩,⟨prism1Modes.m6628,[input4]⟩,⟨prism1Modes.m310,[input5]⟩,⟨prism1Modes.m148,[input6]⟩,⟨prism1Modes.m130,[input7]⟩,⟨prism1Modes.m1222,[input8]⟩,⟨prism1Modes.m1060,[input9]⟩,⟨prism1Modes.m574,[input10]⟩,⟨prism1Modes.m6838,[input11]⟩,⟨prism1Modes.m1006,[input12]⟩,⟨prism1Modes.m520,[input13]⟩,⟨prism1Modes.m358,[input14]⟩,⟨prism1Modes.m304,[input15]⟩,⟨prism1Modes.m286,[input16]⟩,⟨prism1Modes.m9236,[input17]⟩,⟨prism1Modes.m9074,[input18]⟩,⟨prism1Modes.m7616,[input19]⟩,⟨prism1Modes.m3242,[input20]⟩,⟨prism1Modes.m2756,[input21]⟩,⟨prism1Modes.m7454,[input22]⟩,⟨prism1Modes.m1136,[input23]⟩,⟨prism1Modes.m13394,[input24]⟩,⟨prism1Modes.m9020,[input25]⟩,⟨prism1Modes.m13232,[input26]⟩,⟨prism1Modes.m7400,[input27]⟩,⟨prism1Modes.m6914,[input28]⟩,⟨prism1Modes.m13178,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[5]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span850 : prism1Modes.m850.Span models[5]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span364 : prism1Modes.m364.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span202 : prism1Modes.m202.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span6628 : prism1Modes.m6628.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span310 : prism1Modes.m310.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span148 : prism1Modes.m148.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span130 : prism1Modes.m130.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span1222 : prism1Modes.m1222.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span1060 : prism1Modes.m1060.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span574 : prism1Modes.m574.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span6838 : prism1Modes.m6838.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span1006 : prism1Modes.m1006.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span520 : prism1Modes.m520.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span358 : prism1Modes.m358.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span304 : prism1Modes.m304.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span286 : prism1Modes.m286.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span9236 : prism1Modes.m9236.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span9074 : prism1Modes.m9074.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span7616 : prism1Modes.m7616.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span3242 : prism1Modes.m3242.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span2756 : prism1Modes.m2756.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span7454 : prism1Modes.m7454.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span1136 : prism1Modes.m1136.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span13394 : prism1Modes.m13394.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span9020 : prism1Modes.m9020.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span13232 : prism1Modes.m13232.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span7400 : prism1Modes.m7400.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span6914 : prism1Modes.m6914.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span13178 : prism1Modes.m13178.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism1Rows6
