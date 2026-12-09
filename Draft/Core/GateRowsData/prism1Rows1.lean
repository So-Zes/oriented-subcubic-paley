module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1 elementary gate -/

namespace Seven.GateBits.prism1Rows1

def input0 : Chunk := ⟨0,
      wordBlock 18 60 0x7664e0b9386e4e1d9d88e622a738cd9a3c6598e626a5c9aa2e6b5c9ae4e90aea70529c2aa8096a026a8676b421b022ec0aeb822ee45db9336e51db96a30666c1c5b1013c41cf10eec81cf221cc8bc33065cc8bb32f0ccd9b40cdd18ab4631d4bc356312aaccb4e851cb96998628518a21704b9d97094dc28c0aa3052a0b3b9663060ac417732e8 ++
      wordBlock 18 6 0x5664d8b9368599c0ae705cdd958⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1Modes.m8868.check models[5]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 18 60 0x876aa33a88f1963d42949c252d494bc2534494e125d4298d626a449ad0685a1a31968ca5a33529c9ca8476b5a1ad6a2c08bb16a2e08bb9262e5a1c1a9b06d6c1c5b074ac419710d6c445b166ac819722f0cc9133266ccb5332f0d01cf52d40614c186a08a7022a61143445312aa70d7424f311473170435d942871aa6b81a829ae581c414f32c4 ++
      wordBlock 18 6 0x4f6a94781764cde9427a5620d4a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1Modes.m8868.check models[5]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 40 0xc89961c5d9ae068c14b9607105dccb10448b14c58688b22a2cb4a831ab8d4f03aa2d0716466a11d1d4f6a946f155c59911668475d1167645a0c65876aa23588cea26b5ca322e90aeb022ec0aeb16a2e08bc19972065cc19752f0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1Modes.m849.check models[5]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x86e4e1daa8a9ce33668cea23c6594e526b589ad726b989ae728d93a365290aea464e9c1ca8476a19dad086c0aeb10c6c5a8b9176e4cdb947706cdc1c5b0766c43bb112ec58ab2073c8bc33065cc99732eecccbb3366d0337462ad18c752f02aaccb4e851cb96998628518a21704b9d970871765370a302a8c14a82cee598c182b0621c417732e8 ++
      wordBlock 18 7 0x14ccd62e4da11d702b9d9737664de958⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1Modes.m7410.check models[5]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x8352a1da8876aa23588a9ce33a88f1965242949ce52d494bc25d4298d626a449ad066b84a31968c8ba33528d0da3686a073a8696ac9cad686b5a8b022ec5a8b822ee48bb9272e501c199706d6c1c5b10d4c59ab3065cc997466ad4b5352f0d5908186a08a7022a61143445312aa70d7424f311473170435d942871aa6b81a829ae581c414f32c4 ++
      wordBlock 18 6 0x62e85e94a7a561eb018294e0ba1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1Modes.m7410.check models[5]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x4f6a947aa5664da11d68599c0337645a1b93876761daa8a9ce33668cea253669ad726b9ca30968d93a7052a19dad086bc2ab02bac431b16a2e08bb9036e48db967706cdc419710eec58ab2073c887322f0cc1974073d0337460ad18ab5214d58c4aab32d3a1472e5a6618a1462885c12e765c21c5d94dc28c0aa3052a0b3b9663060ac417732e8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1Modes.m3036.check models[5]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0x7ac060c658352a1c548cea23c6a8f50a525494d1253849750a63589ad2e6b849ae868c8ba369690aea7272a0a5a8696b5a1ad6a2bc84b022ec5a8b822ee5a1b96a30656c199706d4c1b5b106ec435310d6c59ab2065cc9ab32f0d01cf466ad4bc356420614c186a08a70450d114c4aa9c35d093cc451cc5c10d7650a1c6a9ae06a0a6b960732c4 ++
      wordBlock 18 2 0x704cdd958⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1Modes.m3036.check models[5]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x51cba1c5d47475911d7445a1daa8a9ce6b5cb02bac5a8c81cf22f0cc19752f0062702331111a8b54235acd3d2e5a311d81494e066a5da329aa198b902b0653cc884c68b47459915868561ab1d7ac760a658a99691a8a72babcaed03c34673064582265089cc231d111cc448b2abc0b4ae35bc146f05a4758b167645a5273a322ee48bc19973265 ++
      wordBlock 18 1 0xaab3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1Modes.m1578.check models[5]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x68475a166705cdc5707604dd913765620b93831961193876761daa88e6233668cea23c6598d6265589ad726b9ca42ba9193a8676bc2ab02bac0b3b16a2e08bb9036e80ac43bb18e8c81772073c8bc332f0cd0874073d0337460ad18c756312aaccb4e851cb96998628518a21704b9d970871765370a302a8c14a82cee598c182b0621c417732e8 ++
      wordBlock 18 3 0x147aa563c15993⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1Modes.m2550.check models[5]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0x55e0568c25a4296b8162d2d911d68475d11676561e9587ac060ba18352a2a738cea23c65949c25384995626b4ba32368da5a42ba9c9ca82baa1a5ad6a2c08bb96870656c199b066ac1b5b10d6c819722f0ccb5332f0cd197466ad4bc356420614c186a08a7022a61143445312aa70d7424f311473170435d942871aa6b81a829ae581c414f32c4 ++
      wordBlock 18 1 0xc74a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1Modes.m2550.check models[5]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 60 0x2adcd47aa5333558f05a4758b66705cdc57076459d973831961d9c876aa23668cd9a33a88f1965394996626b5c9ae626b9ca364e9c2aa8676a398af0aac0b3b10c6e41dc085306cdc43bb182ac63a32065c81cf3421d01cf40cdd18ab52f0d58c4aab32d3a1472e5a6618a1462885c12e765c21c5d94dc28c0aa3052a0b3b9663060ac417732e8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1Modes.m1092.check models[5]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 18 60 0x5ae0599586acc5c14b764c5e94a7a561eb0188d622a738ae8633a88f1963d4294e12574295e066b4b9ae1285a1a322e8da1a36969c9ca8696b5a1ad6a2bc84b022ec0aeb16a30665c1b5306d6c2b5310d6c8bc3326ed19ab52d4d4bc356420614c186a08a7022a61143445312aa70d7424f311473170435d942871aa6b81a829ae581c414f32c4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1Modes.m1092.check models[5]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x704ba1c5d871aa6b81a3052a0b3b96070621c4174191608994448b353c139a874459d91698d62e08bcc99403160222c96ae4b47643a8929cc32ae0d1945316161cc651d1a22c8a8b313c0c6ae39560ea8b41c5919a8474755716563c1911664475995868475e9588319623588a9ce3c65a42bab5a8b022ec0aeb16a32065c81cf22f0d01cf52f0 ++
      wordBlock 18 6 0x3122d191688994d7424f3114731⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1Modes.m930.check models[5]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 46 0x4de85da1476c065b819b52a80a6a9086a431a9686ec0abb072ec84c0337121cc4b5312e8cd887362acd9081358093c049a836a2d37169b1966d5c7445b306504ab8131609194251d121cc488b293c0a5582dab948f0526a16d1d6045a135884ea25a73a022f0065⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1Modes.m8814.check models[5]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 44 0x4de85c82a72529da3176cc65b8196e4e6c5d9b52a80a6a064eec0abb27300cdc4b533621cd8ab366a36bc537aa6022ddb169b5728065cd994d4f004ab8131609194251d121cc488b293c0a5582dab948f0526a16d1d6045a135884ea25a73a022f0065⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1Modes.m7356.check models[5]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 47 0x21da8876aa6b5c60435da14768c65b819b10a80a6a90c6a5a1bb02aec1cbb21300cdc48733621cd8ab364236bc537164dea9db169b19680aecd99736667445ae08bcc19412ae04c5824650947448731222ca4f029560b6ae523c149a85b475811684d6213a8969cf0065⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1Modes.m2982.check models[5]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 43 0x18166768c5db3196e4e6c429b1766d4aa90c6a5a1bb072ec9cc487312d4c4ba3362acd9a8247036bc537aa6022dc88b9b5728065c045b306504ab8131609194251d121cc488b293c0a5582dab948f0526a16d1d6045a135884ea25a73a022f0065⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1Modes.m6870.check models[5]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 47 0xb7664de0537a15b335c82a72529db0176cc65a5396e065b939b50a6d4aa9686ec0abb072ec84c4853121ccd8873642cd9a8da8b36bc537aa604766d5ca02bb0073cc19412ae04c5824650947448731222ca4f029560b6ae523c149a86045a135884ea25a73a022f0065⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1Modes.m2496.check models[5]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 45 0x1da3176cc65b939b10a6c5d9b52aa431a9686ec1cbb273121cc4b53362acd9a8daf14dea9808b7222e6d5ca01970116c4c58151d0a1cc42ae4e6a2e08bcc19412ae04c5824650947448731222ca4f029560b6ae523c16d1d6045a135884ea25a73a022f0065⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1Modes.m6708.check models[5]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 42 0x4de85c82a72529da14768c5db319b10a8193a90c6ec1cbb2730053c0337121cc4b53362acd9a848ae36bc537aa76c5a6d5cbb22f366510ab8d4f004ab8131609194251d121cc488b293c0b6ae523c149a85b475811684d625a73a022f0065⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1Modes.m876.check models[5]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 40 0x76cc65b8196e4e6c5d9b52a80a6a064ea431a9662a5a1bb02aec1cbb273121cc4b53362acd9a8daf14deaa6d5cbb237366605475d11604ab8131609194251d121cc488b293c0a5582dab949a85b475811684d625a73a022f0065⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1Modes.m390.check models[5]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 43 0xa0f3285753d14503cd41ae62c718d1474c52115d846ba56719a986868ac19c70a61cd1841913064602266089c0448d112a0ab5c2d2a0d6f14f6a946f15a461d913876aa52709ad72e48dcc99818aa08c7044712abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1Modes.m2478.check models[5]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 46 0x35a093d0470535d8309a906e418c434f32281a228868a31aa8d68a434511d1c7ac720a618a9c691aeaf2ab5671062a01913089982318111c0448d2ad70b4a835bc53daa51bc569187644e52709ad72e48dcc99818aa08c7044712abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1Modes.m2316.check models[5]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 42 0x70535d830a869ae418c434f322868575eb1ca46babcaad03cf5671062a01913089982318111c0448d2ad70b4a835bc53daa51bc5691862c4dd913876aa52709ad728c8db92370666cc99818aa08c7044712abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1Modes.m858.check models[5]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 40 0x5ac718d146857611ae8ceba567199576868aa46ba9caaaf2aac1aeba22b20f3cd18740f3d19c418a80644c191808998227008c6044702ad70b4a835bc53daa51bc547aa5a461d913949c26b5ccc99844712abcd8b14875770661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1Modes.m372.check models[5]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 27 0x322f0d4bc0031431aa8e55d4345158f364575ab1c7ac720a618a9c633aeaf2aac1aec83cf40f3d59c418aa08c7044712abcd47ae62c521d5da322b0661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1Modes.m210.check models[5]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 18 0x6045a1d5da022f006504c502471122a8a55d2daa8daf34deb948f35b471db1484eba5a71bb22b3661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1Modes.m2262.check models[5]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 21 0xb6ae5b475811662c525a73a022e8c8ac0197066104c702471122a8a55d2daa8daf3523cd6d1c84eba5a719b5773661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1Modes.m318.check models[5]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 19 0xa5582dab949a85b4758b1484ea25a73a022e8c8ac0197066104c70247136bcd37ae523cddb14bb22b3661⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1Modes.m156.check models[5]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 22 0x71dba59b0aaeceea84bae2f1cdccf10b3ce50847421251012c40ae2cab8d2964d495651d61c8658739a12a8a93c312b0c4d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1Modes.m3408.check models[5]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1Modes.m8868,[input0]⟩,⟨prism1Modes.m8868,[input1]⟩,⟨prism1Modes.m849,[input2]⟩,⟨prism1Modes.m7410,[input3]⟩,⟨prism1Modes.m7410,[input4]⟩,⟨prism1Modes.m3036,[input5]⟩,⟨prism1Modes.m3036,[input6]⟩,⟨prism1Modes.m1578,[input7]⟩,⟨prism1Modes.m2550,[input8]⟩,⟨prism1Modes.m2550,[input9]⟩,⟨prism1Modes.m1092,[input10]⟩,⟨prism1Modes.m1092,[input11]⟩,⟨prism1Modes.m930,[input12]⟩,⟨prism1Modes.m8814,[input13]⟩,⟨prism1Modes.m7356,[input14]⟩,⟨prism1Modes.m2982,[input15]⟩,⟨prism1Modes.m6870,[input16]⟩,⟨prism1Modes.m2496,[input17]⟩,⟨prism1Modes.m6708,[input18]⟩,⟨prism1Modes.m876,[input19]⟩,⟨prism1Modes.m390,[input20]⟩,⟨prism1Modes.m2478,[input21]⟩,⟨prism1Modes.m2316,[input22]⟩,⟨prism1Modes.m858,[input23]⟩,⟨prism1Modes.m372,[input24]⟩,⟨prism1Modes.m210,[input25]⟩,⟨prism1Modes.m2262,[input26]⟩,⟨prism1Modes.m318,[input27]⟩,⟨prism1Modes.m156,[input28]⟩,⟨prism1Modes.m3408,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[5]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span8868 : prism1Modes.m8868.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span849 : prism1Modes.m849.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span7410 : prism1Modes.m7410.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span3036 : prism1Modes.m3036.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span1578 : prism1Modes.m1578.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span2550 : prism1Modes.m2550.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span1092 : prism1Modes.m1092.Span models[5]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span930 : prism1Modes.m930.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span8814 : prism1Modes.m8814.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span7356 : prism1Modes.m7356.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span2982 : prism1Modes.m2982.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span6870 : prism1Modes.m6870.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span2496 : prism1Modes.m2496.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span6708 : prism1Modes.m6708.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span876 : prism1Modes.m876.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span390 : prism1Modes.m390.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span2478 : prism1Modes.m2478.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span2316 : prism1Modes.m2316.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span858 : prism1Modes.m858.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span372 : prism1Modes.m372.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span210 : prism1Modes.m210.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span2262 : prism1Modes.m2262.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span318 : prism1Modes.m318.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span156 : prism1Modes.m156.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span3408 : prism1Modes.m3408.Span models[5]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism1Rows1
