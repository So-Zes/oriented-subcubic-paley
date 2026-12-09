module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible1Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible1Rows4

def input0 : Chunk := ⟨8,
      wordBlock 15 60 0x2d9c5bc8b8817a9343c6c0cdb19b8c37226e8930726314c6a9b4537927484e949d893b927915032a079481a9105286a5214a829595a98b5816b1adac843d08d6141c285858d0bca17ac36095072a3a551cace95e92d8e60acc29990b32ae668ccd4285256a4d0c9b1952b50bd25664cd5 ++
      wordBlock 15 29 0x4ac62a305630b7a970835e86e513d4a829506aa345489a9425322b4416a842d485d90eb2662941929105404a8415192a9056b0b1a968e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible1Modes.m364.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 15 60 0x2b5658d0b1a97102e645e54bd11a1e34686c44dac9b633744983931a26354ce89d213a8a82b5064a11948829435290a5414aca95e5834b0a9631ac6c5a2ab6556d1421e846508d613a428385410d825064a1a9447298e545ca9995472d326114c2b99573688a8297114e9ca069421cc2c ++
      wordBlock 15 27 0x10e94b1716882f54b6ae115c24384cd0d1a1ba43a394872d225ae4b5e96c130526a6142c291052a4a8195082a3254a4aa41585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible1Modes.m364.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 15 60 0x732ae669d0cba74751cea65da63ba2a03d40ae81ad063a0d741d286750d5a22b446a88ed443a9535316a66d4e9a9eb540ee165c63b8d97346e8d5da2c05780d7047609ec153845708d6135c46989d3142e305c68d8d7b1b1e366cc659b4738ae7327086e98ddd1d0f5aa0b7457143668e ++
      wordBlock 15 18 0x1caf55abb99b8bd719ae60ececcc1d184730ae62bcc68dc233885710ce469cc1b993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible1Modes.m364.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 15 60 0x616ac6b1c23385070b4e1c9c42b910732ae90dd303a627510ed31db1bba0a0bd41d28795443a88d51d6a675506aa1170b2e22dc60b8c771b2e685ce2ba357656ed6602bc16b846b0a76284c5418ad31af6363c6cd8dd334466f2ce219c5b39930757086e641d46511ea991847b183674e ++
      wordBlock 15 14 0x1caf5585b85773aaed0622cc5c19ab33686756cecd9dd183a30ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible1Modes.m364.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨17,
      wordBlock 15 60 0x7322e669d303a62751cea65da63b597722ee65dd0bba2a06b41ca86750d5a1e9446aa14d4a9a98b5336a7ad506aa117182e665cd0b9a373b2e885da2bb59807b04760a9c15d83d708d6159c2b58a1717a631ec6c58dd33396686cd539b473796706ce219d333b1511ea991718b1436306 ++
      wordBlock 15 18 0x18c562ecc58d8b833646774606ac17983931a97084e141c393885710ce441c8d395a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible1Modes.m364.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 15 60 0x732ae989d3a3a837510ea2ddacbb637718ee828395074a1e5446688d512ba8eb533aa81d506aa1154a6e2adc60b8d97342e715d95bb5982a705660b5c233846b095e159c50b8a8315a6303c63d8d8f344668ccde59ccb3a430756156e20dcc83a8ca23d5116a645c62c1578c1b1b06711 ++
      wordBlock 15 11 0x17683155e685cd6b9b433b8b0a9708ce141c2d3872⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible1Modes.m364.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 15 60 0x7546ec65da63b5976c6ee31dc8bb997742ee8a86ad0f4a25750a6a4454a9a98b5332a675503aa115466a94d5a9b9997346e765d10ba23768aed6601ec06b823b04f60a9c15d83d708ce12bc2b58a0f142e2a0c6078c431b16363c6e99a1b368e6f2ce90c2adc41d0f5b9ab8d833476711 ++
      wordBlock 15 16 0x769773ab18c6774603cc0d58d638867110e2adc88395a7322e669d473a99⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible1Modes.m364.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨24,
      wordBlock 15 60 0x7034e119c443993732ae669cd5ba887516ea65d8cbb4c76b2ee8a80f5035a0e741d288cd11aa887511aa54d503aa1154a6e165c63b8d97442e88dd95bb45807b015e035c153845711a6283c5418c431a3635ec6c78dd33196688ce919d45855b8437106e98ddd1d505ba2b82af1b0674e ++
      wordBlock 15 17 0x3b5c76bced85dcd55abba5376af18d6674cecd9dd181ab07360e8c2a58af31a3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible1Modes.m364.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 15 60 0x99a733ae6b1cd91290a52a4a8195852d1c5c18b8a97322f1c5e54bd49acc36186c68d8e1b1e36c66e44dcca6514ce899d53a527724f22a119481a91a588ab1556aaad5a5ac70a0e142c2c695072a2e54ccaa3959d2b8e57a4b639953333266a4cec9b2a5414ad497915086a5696b142f4 ++
      wordBlock 15 42 0xa95954d2b1a5664bc317ae36c46e993a6a7754f52a17943aa913522aa4794a5295352aab4516962d455abab6456d4c26384cd09d614f42ab85650ad616a42e385cd0d8a52cca6195872bce5b14c83⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible1Modes.m365.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨1,
      wordBlock 15 60 0x95a72bce5ae4b609909334e675cd559acb36a8a4294882a065420ac415a02b505a38b6717062e1c5e38bc8179635986c30d8e1ba03744991936727484e98a11942829035220a5614c82c635aaab582123426085090a82156436094c72a225474ace99a933b0a82a67250870bd25664cac ++
      wordBlock 15 42 0xa66151e2a6a5618b4616b22d985ea8d9a1b60374c9d353ba27754f2ca1cd48aa91e528aa5554aea99a58d6b4156882d2c5a8ab5416aeadaa84cd0a7a15942e387450e9a5304a62950d2a8255a4ac3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible1Modes.m365.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨3,
      wordBlock 15 60 0x96c332a26ad1485291052a4a8095192a525614ac415a02b5056b0b4716f22e645e38bc817952f526b30d861b1c36b26e81328a6754de49d293c8a84250a0a16948d29595320b11562aac6058cab1b16ad2d9585e52a225474af496b332a66b14d952e226c654ad2d62850d0bd25664cac ++
      wordBlock 15 38 0x13d728ca299853a4a82154c2b1a5638b6517862f105eb8d7a1b9e4ee29e393d4a9025222a5094a8a9725a28b6416d02daa848b099a13942b285890d8a1ba4a5994c12a7a550cb5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible1Modes.m365.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨7,
      wordBlock 15 60 0x2856540cac295ab2b5858d4b6717152e645e38bd49a1a35986e30dcc9ba24c6a9b45379274c4f22a0ad419294352b2a57960d2c2a5856b4556aaad5a5ac6b6896d6423585070a1616342f285eb2a0e545caa395a32bd260acc22985530ae6664cd199d85414ad4963237469d3940d295a ++
      wordBlock 15 30 0x16c2c21d2e146d78dcf1ba64ecc9dd13d4a94652e4a6554d5ad5d5ac3088a115c2d485ab0b5a171c2e686e90e8e1d34b5e998b3336669cce3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible1Modes.m365.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨8,
      wordBlock 15 60 0x28505214a4414c82a1056acad6168e2de45c40b8a979634346878d661b0c3638983937927484e98a04140c281e51a0a4414a1a94852a0a5616112c2a5a2ab5556b02d635acb087a110423285410ab216342d094352b22565cae395e9306a6664cd099c45414b191ba34c649d3a17a4a8c ++
      wordBlock 15 28 0x2b0c5638bd317ae374c9dd54182915528cb4b16a2ad5d5b46b6ae161c2ec950d2b52579cb5c982130a264d4cd399d7358e6d59408⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible1Modes.m365.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨9,
      wordBlock 15 60 0x283250aca42948829905420ac296312d9c5b44b8817152f1c5e54bcb17a934466c30d8e1b4c36b26e64dd0a6114c529b393a4274c5020a06146829105290a5414aca95e5856b5816b2ad95844108c215642c685eb0d825444a8b95472b3a571cc2b991932a6655ccd099a2541650cccac ++
      wordBlock 15 40 0x98305e18dd326304d909bd53a327744eeaa0c1461a915528aa5194aead2c5a8ab57210c422384570b9a179c38695092b0e5684af195e72d7a5b04c19984730a2662ccc899a7338e6c89408⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible1Modes.m365.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨10,
      wordBlock 15 60 0x999b33a4a4414a929905404a8c95292b0a5a38b67178e2f2a5e58d0d1a1e36186c68da61b9937429839368a6f24e949d893b92791503ca3414aca95e5854b5696b2c220846108ca14242a085690b1a17942f5943d2a3a5674b4c9845328a654ccd19b2a56a4b889b194e9ca0696b14cd5 ++
      wordBlock 15 38 0x25631ace371c6e9931726f54e8c9d353baa8285060a3c94812911528aa5194a529915840b0a1688ad145a58b5156aeada58421086a117436286e928625434a9e95e52d866144cc5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible1Modes.m365.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨11,
      wordBlock 15 60 0x2b0a56acb0896352d1c5b38b6896f22e2a5e54d0f1b0336346e89308a6314d9c9bc93a527725020a06540f282b51a0a50d60d2c295a2ab5696b1ad655b2ab68a10f4230846508d6142c2a0858d0b821784a1a94472a0e545ca999591308a614cca299533344a1495053746a56a1434cd5 ++
      wordBlock 15 28 0x2da05c2937aa74d5060a0d5461a913528ab5356d5c21a84570bce1b1436395e330a2662cccd99a73694a041419285050aca4414c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible1Modes.m365.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨12,
      wordBlock 15 60 0x9b285064a15948829905404a9495ab2b5858a4b6717322f1c5e58d661b0c36346c70db1a6114c5298c536726d14e989d89408281851a0a50d4aca95e5856b5696b1adac844108c2141c2b4858d0b821784a2395072a22545ca99959d2b46571cc29995332ae6d6171137469d3a50ccacc ++
      wordBlock 15 37 0x150c2b0c5638bd31b9e374c9bd141828c35204a5194b92c205a22b4516d1adab85870b12176436386e90e8e1d64aa195a92bc6579cb5e96c5304260ccc239851328e669cce3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible1Modes.m365.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨13,
      wordBlock 15 60 0x998b334e6719485291052a4a8095082a3254a4ac295ab2c6a5c40b8a97322f2a6868d861b1c36b26e8931aa6f24e909d313a8a7725064a40d488294852a0a5614acac2b5a2ab5696b02d635b450a0e15042b485e50bd61b04a2395972b8e5a64b59982b306a6114c2b99c46e8d3194cd5 ++
      wordBlock 15 31 0xa5056c2c3a594265230a8216882e0a5c2930526f54f2aa0d5469a9455306a64d4caad105ab2b58610d422284570b0e16ac2e295a72bca579cb60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible1Modes.m365.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨21,
      wordBlock 15 60 0x2e1c5c54b99178e2f2c6830d1a1b0c36346c78dac9b8c4c1c9845314a6344ca299d53a527514ec4a06540f282b508aa119481a91a5286a5654af2c29588ab155632ad155aaab58d6d6422c846b0a0e142ca1c943d2a0e545caa396b33056615ccaa9ac536b0a1495053746a56a11a4a19 ++
      wordBlock 15 34 0xa4697ae4e9aa54d4aaa9ab5b2909d615142ab856b0d8e1b34386874d28c6519ca6195452d3a5b0cc23991b328e6ad142c286a5214a8195062b565844b149635⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible1Modes.m365.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨22,
      wordBlock 15 60 0x2c6a5c18b8717152e2c5cc8bc717902f2a6878d1a1b1a363c6d30dc61ba03744983931aa6744cea9d213a6281e508aa141481a9105234a5214a829585320b069615ac4558aab18168aad4c5aaab5956d64220846508d61304284850b0ab215a4360944728d260acc229b4498c96164a8c ++
      wordBlock 15 33 0x168594885a20bd517ac2f5c6e4d3302790532ab68e115c244848b0e8e50c4a6094e92d725b04c109b4736aa6d5942c290a5220aa415852b105680ad41634⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible1Modes.m365.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨23,
      wordBlock 15 60 0x34186878d1a1b1c36b26d8cdc61ba04c1c9845314a6314c6898d5328a6754e909d313a8a8185032a0ad422a84650a0a4414a1a95852bca641615ac5558c6b1956362d155ac0b58d6cac21e846b091a1304284850b0a8215a4360944728d25444b4c96b33056614cc2b991854153a74cac ++
      wordBlock 15 34 0x1337148d2c605e80bd626695a90b5721a34363943128c6519cb4b969d2d725af4ca89b293694a4294882a905614ac415a02b5056b0b0716292c625c54bc81795⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible1Modes.m365.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 15 60 0x2b4056a0b0716112c5258d4b83170e2e205e38bc817962f446868d861b1e37406e8930726294c6a994533aa74a4e989d4540ca81e5064a115423291052b2a64160aac1a5852b11562aad555ab4b5956d14220846108ca123428485690e8254ccc2a99525c44d0c9b194c64a56a5464cac ++
      wordBlock 15 40 0x872d35726d4148c2b0c5e18d0727a2528aa5394aaad2c5a8b086a117427585050e8a5044a0e943128ca530ca8495432d3a5af4b61990535566ad4d6528105064a5495012a0c5420a949588⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible1Modes.m365.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

theorem span364 : AlphaIrreducible1Modes.m364.Ranked models[1]! AlphaPrefixes.p31 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7))))

theorem span365 : AlphaIrreducible1Modes.m365.Ranked models[1]! AlphaPrefixes.p32 0 14 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p32) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p32) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p32) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p32) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p32) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p32) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p32) input14 (by decide +kernel) h14)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p32) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p32) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p32) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p32) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p32) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p32) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p32) input21 (by decide +kernel) h21)))))


end Seven.GateBits.AlphaIrreducible1Rows4
