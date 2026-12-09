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
public import Draft.Core.GateRowsData.prism0Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism0 elementary gate -/

namespace Seven.GateBits.prism0Rows6

def input0 : Chunk := ⟨1,
      wordBlock 18 60 0x72cc1cb4872d29d0357444e1a6886d621b5a86d7a3a608ee8a634c98d6a638da104e8423a109a848ca123a941ea50ae9594a868aac35ab262aca1ab2c2ada3b32a2cca9b82330213c08570263c0b3702cec0b570660c4347161ec59531668c5b4316d5cc0a7302bcc18b30e2d08af4235d0b2815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 6 0x59c69891162455a81e6a0d5cb0a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism0Modes.m850.check models[4]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x62545a95972cc9cd4b74445dc3378409e15985e5617ac8697a1d598ee8a54469750e5d73976466159999126a46a0e5683a2a108e848ba56b2a635aa076a835ab066ada3ac6b3020bc098f0265c133b08cec234710d1c50af162cc687b3062cc30b30e2ce0bb3a2ed08af4233d08d742f2d43c8d4d64e695ca2e7440a634bab0cee081c58773044 ++
      wordBlock 18 5 0x1679d6158d8911624558916⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism0Modes.m364.check models[4]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x86d621b5e8b1823a669465254749754e614c98d6a638d99d328413a109a85a3a22368995a507aa635aa07aa835ab262ada0ab686ada3b32a2cca9b806ae18cb8a36e41ec098f02cdc0b570466c133b08cec2347142bc58571654c59a316d5c687b3062cc38730e2cc3a73866ce9834235d0b2815130a198428d2eaa16718625865c70a165302ca ++
      wordBlock 18 8 0x72c29cb487544ddd137853203a285e561a50⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism0Modes.m364.check models[4]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 53 0x1d111760d61a5ea868ae08cb907b10d1cc18b322b25aa127186c585b9616ec0a4a70b4652d594b720760cad8b2b664400988048c0244494ab26d7926f54a479bb62909d64dabd9b30854c2158ccace39d3108ce423451795573459a1e6a079a83578532039580e8a2d638ee8a942bb30af2635d08af4235⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism0Modes.m202.check models[4]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 51 0x14d2b8697a5d91a123a84cec098f161504c68b6a836bc937a54deb16d1876c09db10969c26d59bb206ec88cd913366004aac13150918c251e121d4488e2957948f560445c80e7253a13aba0232a5a3c018b12d52d58d68ce760d65395b907b322b2958d48ce60531c83584e5681a2c0347122b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism0Modes.m6628.check models[4]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 50 0xa123b0263c50af1615c5b571a1e04c682474122a4b6a836bc937a54deb16d035b461db109691a5a709b566a433bb206ec88c48773644cd98012ab04c54245e0918c251e121d448b5523d581117253a808ca968f0062c4b55c14c94e56a1a2cc8aca56352339c83584e5681a2c0347122b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism0Modes.m310.check models[4]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 51 0x2ada3b30af02e2c585716d5c98d730e2d08d750d104c682474122a4b6a836bc937ac5b4625a46969c26d59bb206ec88cd913366004aac13150947848752957948f560445c80e7253a808cc0188b5635a339c14c760d65395b907b10d1cc8aca56352339814c720d61395a068aa41ec0347122b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism0Modes.m148.check models[4]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 55 0x21a5ea1632e41ec0b8b1615cc38b322bd08af4235d4344428a29d94d4d3353cd39a64e6b94ccb728c1d10486e5a634d98d76ac18ab0c2e082c586330412ea89670c625565c51a163b02e3052ac151e0a1d4291e109d442ab29bd4bb62536ad66cc62445891572d39d11186d7a848ca123aada3b82330262c098f16d5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism0Modes.m130.check models[4]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 33 0x1cc2b74546674ca0e8aa635ab08ee18cc23471a1ecc38816950b48c4a4e2a378d0913724531224ec8943b560c89852370dadcd6b855ae604ca0a568891a9ed6a9b5c1133084ec537b1ade⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism0Modes.m1222.check models[4]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 48 0x98d32ada2ac68b16d105a542d2312938a6de34244dc914c4893b22536d5832272dadcd6b855ae1b6b98132624e99933044cc5b7b1ade05178152b0a17828b510ad4432b29ad4bae259e31880e6205589517283a1a5e97546840ea108eac23b86330215c088f02e2c585730e2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism0Modes.m1060.check models[4]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 31 0x1cc2b8697aa635aa0d71a1ecc388312214244604c20a54c36b4148d14de8213a29b505a542d2312938a8de34244dc914c4893b2250ed5c36b735ae604ca2256a7b5c113b14de⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism0Modes.m574.check models[4]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 48 0x5a542d2312938a8de2ab78dc914ec893d2350ed547b5535ad664c5a37983236148d889570dadcd6b74246156b94ed65c91999326a4ea148ea7b5aa6d70295c113b064cc537b1695c6b78145e054ac28b510cacbae262055895172839d151a103a858cab08f0215c0b8b1615⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism0Modes.m6838.check models[4]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 49 0x2634cab68b16d106254232311138a8de2edacd09135a5531224ec893d2350ed566de60c8a156b86dae53b5976d6604c9a93a8491ab6d714dec5b78285e0a2d442b510caca6b52eb894d2b59e31880e62055895172839d1518697a5d51a103a8423a1632ac23c08570223c585730e2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism0Modes.m1006.check models[4]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 29 0x28995ab08f08d1c6878b36b34a5535235937a59b505a542d2312938a8de34245312250ed583236148dc36b735ae156b98132664ca0a568895a9ed6a9b5c113b084e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism0Modes.m520.check models[4]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 47 0x2e41ecc8af50d105a542d2312938aade2d5acd695372453b224f48d43b560c8d852370dadcd6b855ae1d6b94ed6604c99932a7b5aa6d7044ec193314dec6b78145e054ac285e0a2d442b510caca6b52eb89678c62039881562545d15197546840eab08f0215c0b8b30e2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism0Modes.m358.check models[4]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 25 0xaade35a553d2351ed568de62c89c80e875ae53b59a93a818ca3246a423c193312152958d48ce605321395a068aa41ec034412950948c484e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism0Modes.m304.check models[4]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 49 0x2a835c50af322b2a378aade34244d6953724531224ec893d2351ed583226148d8b22735ae1d6b94ed6604c999326a4ea0a568891a3246a7b5aa6d7044cc1933084ec537b1ade05178285e0a2d442b510cacbae259e31881572839d15197546840eab08ee18cc08570223c585730e2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism0Modes.m286.check models[4]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 37 0x1d43685d7283a2aa696e21bc2347141bce0b426642b58d831260d8d856485e566149a0e4a8889a2656a7a4c119304ce0546c287629d70d4f6533c5ca3686eaa635bab06f162d29d914cc97444a1b92b82273064⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism0Modes.m9236.check models[4]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 51 0x84ce2eb48cace3559108c94265517954e339679559e91836366c49d16480d8e039280e562d639464a5d499758e614998e4a8995ab226b1a4b32270363c133b1664c9990151b0a1d842ad29d70d4d64e6b54cf162585ca3686eaa8594ab06f162d29d914cc962525d112a1692e089c0b4b3064⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism0Modes.m9074.check models[4]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 51 0x21bac971c25d9499d72941bcc5841b12099904c8932b38d0d24265517954c69166c959b3983636258d899585e562d639464a8395a122684cea22268995ab6930264c0d8f0464c133b16d2c6b48151b0a1d842ad353d939ad728da635bab06f162d29d914cc962525d11286e4a85a4b822702d2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism0Modes.m7616.check models[4]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 50 0x3559138c959b25896366c49cb1272d25cd4974592036385e562d639464a5d639764a5d9598526639298e568489a16568995a9e92e192b869302cec23271664c5b4b1ad2c999330c9cc348151b0a1d842ad29d70d4f64e6b54cf1728da1baa98d6eac1bc0b2989497444a85a4b82273064⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism0Modes.m3242.check models[4]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 35 0xb16452b3960c960c4983637352617959464a8889a2656a7a4c119304cec6b48151b0a1d842ad29d70d4f64e69539ad533c5ca3686eaa634bab06f162d29d914cc962525d11286e4ae089c0b4b3064⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism0Modes.m2756.check models[4]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 24 0x25d709ad64a3d92cf14b46db1616e0b5b96190d2e4a7692eaad194b50db60cad886c031201190088926b4927a46c5924d49b464b60c9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism0Modes.m7454.check models[4]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 22 0x25ab49ad64a6952d1b6c585b82d6e586434bb4652d436d832b621bd8b28031201190088926b4927a46c5924d49b464b60c9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism0Modes.m1136.check models[4]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 21 0x1d112b822730640506c2836108b4ba60351d9668872bca5d1098c6ca6645322588ce7434a1b12a1592ad63c0e4b1795⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism0Modes.m13394.check models[4]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 46 0x2d590bace2eb48d5644e3254ace59e5567a45a325856362655c14974592179594e4a5d499758e614998e4a84cea8692a7a4ab226e192c0d8f1664cc324151b0a1d842ad29d70d4d64e69539ad533c5ca3686eaa634bab06f162d62525d112a1692e089c0b4b3064⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism0Modes.m9020.check models[4]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 26 0x6265684cec0d8ca764533261b920506c2836108b4ba60351d938ad59a225d1098c6ca66462325cace7434a1b12a1592ad63b85270392c5e5731a4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism0Modes.m13232.check models[4]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 57 0x21b59971c28c88a56b2acf1ab68aada5b832b0660c5c43175ccc0b73161d08b742f2d43c4b5632ed90cace45e5566c959b3989126258d8995705262d639764a84cea1656a1a4ac692cc89c099302cec0d8f10d2c5b4b26640546c287610ab4d4f64e6b5ca3698d6eac1bc58b4a7645332589497444a1b92a1692e089c0b4b3064⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism0Modes.m7400.check models[4]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 50 0x72eaa54769565295acab3c7175cd0bc81b122133885632b58cb56332b38d0d242339099545e5560c960d8d89957352603958b58e5192985268889a2656a1a4c0d8f0464c133b0664d4348151b0a1d842ad353d9ca3698d6eac1bc58b4a7645332589497444a1b92a1692e089c0b4b3064⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism0Modes.m6914.check models[4]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 15 0xa4642d99148895b22580c972339dad284c4a5b12a0592a563bb5270192c4e5737a4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism0Modes.m13178.check models[4]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism0Modes.m850,[input0]⟩,⟨prism0Modes.m364,[input1]⟩,⟨prism0Modes.m364,[input2]⟩,⟨prism0Modes.m202,[input3]⟩,⟨prism0Modes.m6628,[input4]⟩,⟨prism0Modes.m310,[input5]⟩,⟨prism0Modes.m148,[input6]⟩,⟨prism0Modes.m130,[input7]⟩,⟨prism0Modes.m1222,[input8]⟩,⟨prism0Modes.m1060,[input9]⟩,⟨prism0Modes.m574,[input10]⟩,⟨prism0Modes.m6838,[input11]⟩,⟨prism0Modes.m1006,[input12]⟩,⟨prism0Modes.m520,[input13]⟩,⟨prism0Modes.m358,[input14]⟩,⟨prism0Modes.m304,[input15]⟩,⟨prism0Modes.m286,[input16]⟩,⟨prism0Modes.m9236,[input17]⟩,⟨prism0Modes.m9074,[input18]⟩,⟨prism0Modes.m7616,[input19]⟩,⟨prism0Modes.m3242,[input20]⟩,⟨prism0Modes.m2756,[input21]⟩,⟨prism0Modes.m7454,[input22]⟩,⟨prism0Modes.m1136,[input23]⟩,⟨prism0Modes.m13394,[input24]⟩,⟨prism0Modes.m9020,[input25]⟩,⟨prism0Modes.m13232,[input26]⟩,⟨prism0Modes.m7400,[input27]⟩,⟨prism0Modes.m6914,[input28]⟩,⟨prism0Modes.m13178,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[4]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span850 : prism0Modes.m850.Span models[4]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span364 : prism0Modes.m364.Span models[4]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span202 : prism0Modes.m202.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span6628 : prism0Modes.m6628.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span310 : prism0Modes.m310.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span148 : prism0Modes.m148.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span130 : prism0Modes.m130.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span1222 : prism0Modes.m1222.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span1060 : prism0Modes.m1060.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span574 : prism0Modes.m574.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span6838 : prism0Modes.m6838.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span1006 : prism0Modes.m1006.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span520 : prism0Modes.m520.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span358 : prism0Modes.m358.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span304 : prism0Modes.m304.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span286 : prism0Modes.m286.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span9236 : prism0Modes.m9236.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span9074 : prism0Modes.m9074.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span7616 : prism0Modes.m7616.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span3242 : prism0Modes.m3242.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span2756 : prism0Modes.m2756.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span7454 : prism0Modes.m7454.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span1136 : prism0Modes.m1136.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span13394 : prism0Modes.m13394.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span9020 : prism0Modes.m9020.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span13232 : prism0Modes.m13232.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span7400 : prism0Modes.m7400.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span6914 : prism0Modes.m6914.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span13178 : prism0Modes.m13178.Span models[4]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism0Rows6
