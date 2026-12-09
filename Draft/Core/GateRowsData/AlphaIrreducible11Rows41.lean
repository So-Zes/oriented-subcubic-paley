module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible11Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible11Rows41

def input0 : Chunk := ⟨24,
      wordBlock 15 60 0x7234e64dccd39ab7486e9d1d41bb597b2af68a815d05ea0e7445688ed135a357491a93a54a9aa3354a6b88d903b85971b2e8d5d95bb4580d708ee135c29d858f13a62a0c68d8d7b1ba64a9ca9198cb354e883d221a46b5a66b59d6c6c6adc21b88374c75416e8ae0abc2bd8d83388e74e ++
      wordBlock 15 55 0x15ea9e2a5015a217464eac6d701ae155e8ae86e156c941aa058a7319d66c0e0c9c29b8737290e541cac3c2c7b55444e8cad1a3a4695462ac2d646ae65606ae0adc22c16785cf1586350cab39dc74a86a83d546c0d5831b07362bcc6558d1b2466910d2a5c0d3888⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible11Modes.m1090.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0x888b123652ccac39733311662acc6598d932366ad4da5223c5214a5495852d1c5b38b9917a932066b30d861b6337226e64dd0a075448c99453a527624ee49e45481a91a5286b4556ad2d958157091a13a42c6890b298e57a4b63990b328a6664cd499d93588ad4979152b4b58a17a4acc ++
      wordBlock 15 60 0x315462c8d589ab346388cb1395272e88b311c662e4c5d31568c7a23a919e235c5234a8e958d2b425694b5917863106644cd419a8b35326a8cd7a1b1342ba85d513323064ccc9b59383270e4e2c9cc93d4a86b50e6a34d489a94a5296a54d6762d2c5a8b027a079c266855d0b5216b42e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible11Modes.m1091.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 15 60 0x990935566b2cdaa223c5214a4415082b105680ad416ce2e0c5e58bd1191033206a30d661b0336187689123226046c09919367285a50e4a40d488294852a0a5614c82b4c5a2ab5316aaad65848d098213a42ac86c112162444ae395e9318a642cca29999335267615054ce4a10e17a4acc ++
      wordBlock 15 60 0x330466a0d421a9c35686cccecd231e46689ea95ba40d684a1097a1cf468296e9310a62d4d5d235c52a0a8e97aa2f5c6668d719af436266d71035a11e460c8dd138727164f2ca4614cd2c5a5998b4156962d455abb02ba075c29e85a90b5a173437487211b5a521ca8495872b52579cc6c ++
      wordBlock 15 14 0x852a328315462c918e232c4e5d11a223814b52aea5e08c41189a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible11Modes.m1091.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 15 60 0x290a5220a5495012a525620ad016f22f526640d461acc36186d64dc61b993742891913026464da29bc9388a74a4ea29d893b9284250e4a4694c82b4c58d8b5696cac24684c109d215042ac85691216368c6f295e9318a642cccc99a9338a6764dac2b525c44d8ca95a5ac50a1a17a4acc ++
      wordBlock 15 60 0x88e331748d294b531346608cd419aa35686e11182233446b89ca53a0c25088eb31688cf11ae2b4a5b28ba897722f426a64d7a1b6146e88e81399278e4f52a4094a1294a5a28b4b16aa4075811d02d614f42c485a90dd21c8444589d31a1a354ca5994c32a86570cb61988b31566364d5a ++
      wordBlock 15 5 0x18b2434c8c5119640a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible11Modes.m1091.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 15 60 0x8b531a2a561cb8c999440ac81a91ab290a5614b6897322f1c5ea4c0d1a2335986c0cda61b9137327689015a03542bc9b453a8a7624ee4a0ad419290356b2b0a966aad555ab500d6055c2c68da3288e541caf496b3305660d4c229855333267615a94c649d3940d295a5ac50bd25664cd5 ++
      wordBlock 15 53 0x198a46a91384c15189a46b8a02e20ec4f1291a5634ad095a5305660c8c41998333566a2cd7a1b83372880751a3235e46cc982931527324e8c9d85409a8c35226a5294a9a9835356b57600ec0d585a90b5a17342ec86cd0dd21d34435891b1316274c4f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible11Modes.m1091.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 15 60 0x235650a0a42948829905420b4716f22e9c5e58c0d191035186b30d861b8c3b588d8130726ce4de4a4414a1a94852a0a5615a62b635834b08968aad555acab6b210f422084610a8215642c685a10b82242c4c895e92e8e60d4c22990b333266a4ce299d85414b191ba34c650bd25464acc ++
      wordBlock 15 55 0x8cb0a5a982a31046268d5a235c81ad085a20c443089e133088d194202f5c6040c191983332666acd7a1b9c42c686ad10f222044608d191af26164c449d193ab27665010a0a1415294b59d8b4156aead9481d7084216b43ac88511b5a561cad495e7332a6b2cd94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible11Modes.m1091.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨9,
      wordBlock 15 60 0x999b33966b2cda520565064a42948829905614b1896ce2da25ea4c881a8c36386e44dcc9ba142bc8d81308a6294d9c9b45408282b51a0a4414a429505698b35568aad655b2b00ae055c22084610a8215642b4858d0b42170436088531322368ca2395472b2ca1495a92f229d3a50cccd5 ++
      wordBlock 15 60 0x35e68861182233446b89e19405ab7457430bba21844f18d8c4678a1015602f0c5e98bd71810303060acc4198d0323068ccd419a9936086cd0e82a0f5468c8d791ba27464ec29d993b8a7a95010a0cd461ad2c5a8ab5716aeada5819d057a10842d68833131627ac6f18e9d2b0e578cc84 ++
      wordBlock 15 5 0x189846585280c199ab4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible11Modes.m1091.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 15 60 0x990933166654ccd9b4a4078a14148829905404a8c95292d1c5b38b79178e2f526068c8d1a8c36226d64dc89b9937428579368a6f24e229d453b127724f22a0414192b4c5a98b5556ad2d9581eb087a110423085410b1a16842e089911b463794c1a984530a8ad4a74e5034a56a6564cd5 ++
      wordBlock 15 56 0x29406268d5a235c4e529e195d0c216886113c636311ae284050c0a40958d2b4a5e18c08183231a06a64d821b3436c285d510f222044608d191af23664c5c9cc93a327a95010a0a141828c85204a5095b0ad2c5abab69605740d5842108ba1d34428898b13d6578cba1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible11Modes.m1091.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨11,
      wordBlock 15 60 0x205646aca1a9485291052a4a6415852c2258a4b4716ce2da25bc8c0d19033234688cdb19da240569839308a6294de49d293b127725020a40d5b1ac2259aab4556aaad5a5b4503d610f422084610b1a16842e0885312222644ba3982b308a6154d622a0a6864dd1a63252b50a1a50cccd5 ++
      wordBlock 15 54 0xb631830335488a1117262189e31b1889a9420302060c8c41999333566844d459b4b37066e2cdc9a15d42c685d510f222044609cc93d128085060a44d4a5294b5326b5156aeadaa842108ba1574419898b13d634346a995872bc6579ccc5999533366ad101e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible11Modes.m1091.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨12,
      wordBlock 15 60 0x95e736508d5940828325220a5495012a525844b1897322e9c5e58c8d1a2335186c30dc61dac40568579308a6294d9c9b45388a7514ec49dc940828185056a3415acab635ab4b6b21104230858d0b42170442989111322368caf49945333266a4cec9ac450a4d0ca74e52b4b58a17a4acc ++
      wordBlock 15 51 0x62c8c4d1ab444308d71405ad4281ad106221844c189e113c48cf11a328405204bd31810303060acc68198333566bd0dc19b93406685391102230468c8d7939928085186a5294a5a95352e4b35168a2d545b2900ce108421885ad1066354c74e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible11Modes.m1091.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨13,
      wordBlock 15 60 0x235650d4a42948829525420a9495482f446068c81991034466a30d819b0c36227689015a03546c09c453a527514ee4a0ad41929035220a5214a82b4c56b2b4556d1402b806b02ae07ac36089111bca565cb4c96b3305660d4c22985532326714da22a0a58c8b889ba34c64a0694ad4cd5 ++
      wordBlock 15 60 0x46585280cd51ab446688d111ac235c4e529d055ba2d445b0b0a6220ecb5196e92e2c89a91a32b1a5a28bd518323106660ccc999ab37168075305262a4e649e89461a8d351e4a52d4c1a9935746b3896962d5d5b55007606ac435898b133627ac6a98d952ad2561cad39909332a6669035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible11Modes.m1091.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨21,
      wordBlock 15 60 0x286a5214b0896312e1c5c58b99178e32066468d119a3436186c70dc61d15405680d503aa234448c9839308a6294c8c9945338a7514ee4a40d48d2b63582ab11562aad155ab5007a015c035848d10a65064a2395472d6660acc85994532aa6b1142934326e8d3a7295a5ac508d250ccc2c ++
      wordBlock 15 57 0x18aa284260ccc4d233488d32e5088a91a328625234aa6982b310666acd089a8b37066e4d10f222c460c8d9933327164e8ca04d419a9535306a64d4d5ad5d80eb02d6133434686cd0e1a20cc435888b1236359474e942329866064c1c983b3156632cd559ab440ac88f11ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible11Modes.m1091.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨22,
      wordBlock 15 60 0x2e1c5c58b9917962f44640cc88199034186870d1a1a8c36986e30eca9da2403c80ad01aa075446889d11b0260e5064a40d488291a5290a5414ac2b4c5834b11562aad4c5b2ab68a00f421e844109d21504360890b12225064ba3982b306a6114c852a0a58c8dd1a63284692a326164cac ++
      wordBlock 15 59 0xae0e23419aa46b89ea93d7441d94273028a1017aa2f5c60c8cc199ab36686e0d10f222c460c9889315262e4e1c9c593c727964f44a0214c1a9ab54e8ae8d682ad5d80eb02d610e4244881110a221ac44596b9303260ecc5598cb35566b291ab286a5214a4415482b105680ad4160e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible11Modes.m1091.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨23,
      wordBlock 15 60 0x2b505838b08963133206830d1a1a8c36186c70db19dac406a81d50af226044e88d8130726114c5298c532326514ea2a061415a8505220a5214a8299054c6ad3162aac655a2ab5956cac02b806b091a130428485410ab2214c48894472d325accb63982b32166461a194e9d08d26164cac ++
      wordBlock 15 60 0x35388c111ae2b4384a11062234c75196864654a189535303060acc8c1a1134666c50d9a222c468c8d7933326694e8c9d8540428335296b5156aec0b582bd08421a3435e86e9102220cc435888b12a23a74a439819307260ecc5598cb32966aacd65203c5064a4294882a905614ac415a0 ++
      wordBlock 15 6 0xc4c47462c4c60c0c1999a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible11Modes.m1091.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨24,
      wordBlock 15 60 0x2a105464ac415a02c1c5844b8317a230346440c8d199035186c44ed1203540ea891930726114c529919338a7114ea29d893b928105064a6415a62b595834b0a962aac655a98b56a1104230848d0a1215a442989532a6660acc1a984530aa64614292c645c44d0c9b194e9ca0694ad4cac ++
      wordBlock 15 58 0xc4d19a835428d72218c469981530348d7142029025eb8c191a1134626a6510f222044608c191af27465010a0a14812b615a58b576017407582bd0842117426686bd0d9a1ba4408883310d6222c4818d531d3a518ca6195432d8662acc659909326a6aa901e206a50d4a549501⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible11Modes.m1091.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨25,
      wordBlock 15 60 0x2e0c5c38bc717962f446440c8d199034466c0ced1202b44c08d8130726114c5299453a527624ee4a041415a83250a0a40d4a4299056b2ad8d6152d155ab4b68a055c21e846109821b043a08853298e545cb5996c7306a6114c2a990b328a65514292a0a58c8d0ca6325034a10d4ad2d62 ++
      wordBlock 15 60 0x466111c0c5599aa433c88b93d7421684a11062218c44188d33028a10148d2a3a54d4bd7182b3064620cd089a3134666a2cd51a033446089c1183270e4e2c9e39435a94b5abab6aa108422e84e10e1a2044419891b1a2a518ca439915326a6aa901e223c5214a8415882b4056a0b089629⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible11Modes.m1091.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨26,
      wordBlock 15 60 0x2a525838b0897062e645e38bcb190334686a30d819b0c36226d30dc6223444c09845314a6514e229d293a8a7624ee4a04140c282b50a0a40d48d294852a0ad315acab635b5900ae10f422c84c10a1215a4360885328d2531ca9996992d8e5d1cca29ac450a4d0c9ba35086b58a11a4c2c ++
      wordBlock 15 60 0x316511c0c4d235c4c4cb50a10b42508831110623491a328625204c0818183056660ccc999ab37067651019a11e44588c19334a7325010a1ad439a9135296b07168a2d4a5b2900ce0d5c21084e10e1a20444198a911a2a354c6b294872a866064c149839356880f111e281052a4a809519⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible11Modes.m1091.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span1090 : AlphaIrreducible11Modes.m1090.Ranked models[1]! AlphaPrefixes.p31 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0)

theorem span1091 : AlphaIrreducible11Modes.m1091.Ranked models[1]! AlphaPrefixes.p32 0 16 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8)))).append ((((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=14) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=15) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16)))))


end Seven.GateBits.AlphaIrreducible11Rows41
