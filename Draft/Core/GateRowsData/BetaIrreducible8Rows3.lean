module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows3

def input0 : Chunk := ⟨240,
      wordBlock 18 60 0x16b445af119696ec8d0e34456d115bc459031765063a5196b630a98eb2650f19491256d198912668d9b0b6b02eac2a6d274b5b46d6f1b6346d903b7192e01db8912ec640d358534c942065c7499876b4d60d5845394153c4635c195723a81968ce5ad196bc66c1d9b2166c8dac19ab466b4346d474bb1126285156523aa998a36b046b544edc74 ++
      wordBlock 18 5 0x2d81b16c0c3ac9ae346ec2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m3216.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨241,
      wordBlock 18 51 0x39020ee8854c915e50691a1ab2a30a9943c6668d99b2a6b5cac99ad674b8076e48dba40ae91a0d3583baa19d7069a294206608599876b866b821435610e6a854f196a065ad1972066ccaac19ab466b4346ec44bb32aed1a0ce8a3ca9ad11ad0f1b734439a2153463aa998b2ab046b5346dc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m3216.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨242,
      wordBlock 18 60 0x16c0e60d28c3c85ad116bc632d6b834aec1d0d3243daa19b2a3b618f68a5033952065ac9980766cd2ac99ab846af34ad033b5326d8d1b8076e302b9b2aecd20d34469a58f3ca6085ad346b866af3cadc33b9c6833aa0d58439aa153c458f11a32a5a8196b466c859b236d113bb32aed1a0ce8add130e68854d18eaa65c3398b2ad4d1b544ee102 ++
      wordBlock 18 1 0x25163⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m3216.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨243,
      wordBlock 18 60 0x8cb5834c90ee8859031656c674c1ab286b4c8cbda3b618ee8a3cd28f68a5033952065a1b96a266244ac0babcd2af68abdaab4912d274b6346e244b9b2aec640cb3834d10eea8534c98d32b4d1b9c683561153c458f118d72322e8f2065a3396a065ad196bc65c819b32ab066b444eeccabb46a6acab41d03961153463aa9b4112d4d1b71d2e044 ++
      wordBlock 18 4 0xb606e614c98572534c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m3216.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨244,
      wordBlock 18 58 0x8c34ad8338c3cae81dba34a534c9832ab0d2b834ae8ca0ee8859031921465ad1a21469021a4686aca99b2a6b5caf34abd12af68ad033b4912d274b5b46d6f1b8076e48d14d30675c98214635c195725a8196b465c81988766c1db444ed474b7112e0cabb32a3ca9b7346dd13b911039a215650634c8eaa65c33973c6628db440edc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m3216.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨245,
      wordBlock 18 59 0x2d81b16c0ed8c999b4aec2d94d305ad18cb5a635cb63c6e8cabb076ec8d196b466ca1a46a32f68ce8a3b619686e5d9499b2ab4a9b6346d903b7192e6caba46834d114d3069a2ad346b866b9c6833aa0d58454f118d70655c1a32a3a81968ce5a8196b465af19b2166c8db51d2ec440ce8858d198a16d4440e688559418b2a3aa998a36dc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m3216.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨246,
      wordBlock 18 60 0x162045903196b466ca1ab286b5c8c2a63b618f5863da2943c6548196b26601d99236668d99b2a6b5cac0bab0a9ad33abca9af34abda2b59d2d8d1b640ed913b8076e48db9b2aec640d3583baa19656508198216661dad35854f1163c65a8196b465c81ac19ad0d1b7112ecca8f2a66acab43c6d5030e58454d18eaa65cf1ac11ad4d1b544edc74 ++
      wordBlock 18 5 0x2d81b943466d5cb90743ba2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m3216.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨247,
      wordBlock 18 60 0x98e885af116e5232d69b572e0d2ba32832460e11839920ee883da215e50590318e88674c1a21469021a4686aca8c8da32f68f68a5ac997652601d9ad72b246ac99abca9af34abd12b40ced674b5b46e01db8c0ae6caba4083baa98216b8660ceaa5a819b0766c8db444eeccabb46a3ca997346dcd10e68862ca8eaa65c33973c662cab440edc74 ++
      wordBlock 18 4 0x9458e60d21ae9230f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m3216.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨248,
      wordBlock 18 60 0x16c0c6ba498572e81d94d305b949832834c91640c691a1ad7232f68f68a503395206601d989126b5c9b34ab266ad2a6bcd2b49d2d303b5326d8d1b8076e244ba40834d114d3232ce8f3ca6085b70cc35610e6a85394153c4635c1a32a5a8196b465af19b2166c8dac19add03b832aeccabb46a5233b41d039a215344634c8eaa6d4d1b544ee044⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m3216.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨249,
      wordBlock 18 60 0x98572d01b94d3055a416bc45b948cb5ab0d6bb0743ba215bc4579418e946485196b46aca8cbda3b618f68a66ca9ad72b02eac3dabcd2af68abdaab4912e48db9b283baa14d30675c8cb3ad59419572322e8ea065a3396b465af197206621d9b076b066b444ed474bb32aed1a8f2a6523398a166acab7346e44415650634c8eaa6d044b71d2e044 ++
      wordBlock 18 3 0x5ac91ac686ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m3216.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨250,
      wordBlock 18 60 0x9832a635c0d2a4554c15b4456f11640c5913196b4691a1a65630a98f6aa5033943c6527497652624499a366c2d9b2b6b4a9af34abd12b4912d274b5326d6d1b7192e01db8912ec640d358534c8f3ca508198216661dad3585394153c4635c1957068ca9b0766c85ac19ad0d1b444edd03b832aecca98a16e11a0e68854d118d32628dac11adc74 ++
      wordBlock 18 6 0x8c5865364ba076534c1969650d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m3216.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨251,
      wordBlock 18 60 0x9486e635cb8236e41dba3283902149d054c918e9065ad1a4686b5c8c2a632f69491256d195bc65a1b99216648d99b2a6b4c9ad72b02eac2a6b266ae11ad274b4c0ee01db8912e485b9b2ae91a0d358534c1a68a508198216661dad35ab8660cea839aa14e52322e968ceb466b4346d113b53c433a2b41d039a21534462ca98b2ad044b5346e044 ++
      wordBlock 18 9 0x5b03ae0b86ba4ba34a534c16e5065a58cb5a50d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m3216.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨294,
      wordBlock 18 60 0x7652ee5a5ccb59e14cac68b50d16f6a9e15c7a469e995ad33ad6d1b5bc6d913b92373266d49d35364d644f648dda46b6b4cdad71e9a57aeb2b4d6b70cf534c6e6a9d194769d1e08d7a235ea44ac19ab466b53c6dd03b832aed1acdaa73761d4c4f5681d8d7366856c2a5b1aa6e999d0747a216d0f16e689d04474206d4d1b840b5081d8217634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m3216.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨295,
      wordBlock 18 60 0xb969730d6b86b2e5add6d92b0cead99ab702bb237514cd4591dd94786b1eb5cac0bab0f6b7652e48db9b2ae902ba46aec64cc0bb3712d40cf5233d953366cada46b6b4cdad71ba2e771d1e28d7a68ab866b5652e2cab9c6b534c6c199d19476911db94bb1135113d8c6b635c6e119ba66741d2d074b5113615cd8a15b8666e689e044b440f628d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m3216.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨297,
      wordBlock 18 59 0x1d149adeaae5a5ccbd9e19578696b0ceac35b5a816e649dd94786b5e48d7a64ad6d1b5bc6e6caba46aed12cc99b3b61d43c75159d59d356d1d8077648ddac69dc747a68ab4d6ae19ae71aceaa762ca6c199b9aa769d2b066ad19ad4f1bb112eccacc58736a9cdd875681d8235b0a96e11ad0f1ccc0b63026c119b9a26eaa5d081b53475081⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m3216.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨301,
      wordBlock 18 60 0xccbd9ec447b236b666adc0ad8f1cc8bb5a81d6c0f5b13d9571b3a26ed85d244749d1d44477651e48d7a46ab302ad2a6dd94b8912e302b9b2ae902ba46b34a9cdc4b3881ced875274d644f6364d9b2b691a75651dc747a68ab4d1ae19ae2cab9c6b3961ceaa7534cd544db9aab51d2ec446e119b881b540f3302d8a15b8666eaa6d4d1b71d3628d ++
      wordBlock 18 12 0x7652ded4c7b572b7a2adeaae5a5ccb5b5ad1d6bc5d95badbdae5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m3216.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨302,
      wordBlock 18 60 0x6d199e19578695ec44ac33ab0d6d6a05bdaa7644dda8977651e1ad79215e48db5b46d6f1b8076e6cad43c75159d5a275903d644f601dd92376b1adad336b5c6e585dc74ad35ae71ace5873aa9d544db0666e2a5da44769d1db9478236b066ad19ad4f1bb112eccabb46b3161cdaa756816e206d0f1b540f668d6c119bbaab5346d513b73c76085 ++
      wordBlock 18 5 0x1d94badeab5ad174565d95b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m3216.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨304,
      wordBlock 18 60 0xcd587514cd4591bdaa78571e91a7a656b0f6ac6aab4c9b49d3302ecd2a73b61d48cf5274d540f60adda40b691a7a696b4d1b70cf3961ceaa7534cd544db8a96e6a9d19476a05db9478235e88dac19ad113b53c6dd03b832aed02bb46b5313d8237635c6c6a9ba66741d1e885b41d2d503b846b615c6e689d044b5346e044b840b5103d8217634c ++
      wordBlock 18 4 0x7652f58f178532b1a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m3216.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨308,
      wordBlock 18 60 0x196946cca94e525b9498237362e0f6883daa14c0c53a415324591318e906b4c1ad725244952065a1b98076624499a366cd2d48cf56d1d5d275913d89136485da2176902da46b6b4c0cb3834d614d3059631965469a58f3ca508195346661d0d58439aa153c4635c8c8ba5a339b2173161cdaa73761d444f5313d85325233cc2a7668d8e8bb634c ++
      wordBlock 18 3 0x231a29ae935963⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m3216.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨309,
      wordBlock 18 60 0x1569065a58eb5a3af696e526d5ccd8bb3666d453032f60e358390214c0c554c1765063021921465ad19b286b4c1ad7233a28e99a5033949125a1b9923666cacc0bb3902d40cf6364d9217654cd9b2b6712da40b691a14d3069a2d4d3360440cea8635c19572322e968ce6c85cdc0b51130ce8a523398a1763020e68855948e8ba628dd8d33671a ++
      wordBlock 18 8 0xcc3586da51b6b66ba4cd8db36f6d6d905564⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m3216.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨310,
      wordBlock 18 60 0x1b6b6303694e9065a594e53362e0d33853a415324550315b445d9418e9465ad8eb2656d195bc65a8998076624499a366c2dcc0bb3881ced875274d5a275749d640f5913d807434d6942065c74982173961ceaa7534cd544f661d14e5054f1163c4635c195723a8196b466c85cdaa73761d823730a9d8a17668d0e584634c8eaa6628dd4207634c ++
      wordBlock 18 4 0xd60cf622d176906da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m3216.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨311,
      wordBlock 18 60 0x98237322ecd8b83daa15e50630218e886485196b46b5c8c8da33a28f34a3da2943c65d9498076668d99b2a6b5cce40b5481d59d35689d5bc7601dd92376902da46b6b1a0d3583baa173c4659519d7250819534660850d58439aa153c468ca8c8ba5a8196b465af1cc58736a9cdc0b37610ce8a6acacc2a73302d8c0b674c0e68854d18eaa75081 ++
      wordBlock 18 4 0xcc8d865a51b32a5b94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m3216.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨312,
      wordBlock 18 59 0x263a2cd8d837aa8cb5b362ed458c32f60cc083b610f6883daa1540c554b18e88691a8c8da32668ce8a3a898ed863da2940ce54819686e5a899807666cacdc4b5033d456f5481d644f60add9b2b6885da46a6085ce5873aa90e6aa322e968ce5a8196b466c1d9b2173702d444f608d0ce8858d1ccc0b63021534462ca8eaa65c3398b2b671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m3216.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨313,
      wordBlock 18 60 0x9486e539496e503daa14c0c55031640c5d9418e906b4c8c0ba3a898ee8a3cd2940ce54819686e624499b2b302ece2073b61d644f6364dac6832ce0d3443baa14d305cf119d7254d1ce5873aa9d4d335513d81103561153c458f118d72322e8f2065a3396bc73681cdc0b3761d4c4f5681948cf5303d8573674c0e58454d118d323a2ed8d33671a ++
      wordBlock 18 2 0x9406e63a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m3216.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨314,
      wordBlock 18 60 0xd88b463ad196946cca96e503da20f6a853a418e9465ad940ce527497652601d98912648dced875674d5bc75913d8d936885da40b691a0eea8534c1658c5cf1982173aa9d4d3039aa14e50635c1957068ca96a065ad1972066c1d9b2166c8dcdaa73702cdd875113d8237635c195326acad8a17674c0e68855948eaa65c3398a376085d8d33671a ++
      wordBlock 18 2 0x1b46a31a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m3216.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨315,
      wordBlock 18 58 0x1b69632d694e53362e0cc083b611532455031765063021911065ad1a46a32368cbda33a28ea265a1b9765266cacc99b34a9ced875274d644f648dd9c4834d114d3069a2971d33961d4d3035610e6a858f118d70655c8c8ba5a3396a065ad196bc66c85cdc0b635c0ce8858d198a173302d8c0854d11565062ca8eaa6628dd8a37671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m3216.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨316,
      wordBlock 18 60 0xd11834ce0ee883da20f6a854c91540c554b15e5059031656c5d94196b46b5c8c2a63ba28f34a3da2943c65a1b97652601d99216648d99a373712ce2075674d5d335903d644f6485d92376b1adad3034d60eea85cf1196565081953466085ce58755130d58458f1968ce5a8196b466ccacc5873702cdd866acacc2a7668dd9d3054d18eaa7671a ++
      wordBlock 18 9 0x358331b69230361b3286d5c96e52608d99077362e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m3216.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨317,
      wordBlock 18 60 0x96e52608dcc8bb362e0cc083b610f6883daa1640c591317650630218e886b4c1ad7232368ce8a3a89940ce56d196a26601d99b2a6b5c9b0b75033d59d35689d5b4756f1d5d336885da40b691adac683baa173c4675c982165a819b0766c859b23736a9cdd8751130ce8a3ca9973473302d846b6302d9d3039a218b2a3aa9970ce62cad440f6085 ++
      wordBlock 18 5 0x6d1a8c68b596316b446cca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m3216.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨318,
      wordBlock 18 60 0x96e53322e0cbd83daa14c0c53a41532455031891063a41ad723a898f68a503395206601d989126b5c9b2b66cd2cc0bb34a9d48cf5274d4d935481d540f5913da2176902da46832ce0d344534c953466085ce5873aa9d4d3355130d58458f118d7068ca968ce5a8196b466c1d9b32b5313d85325233d857039a215344634c8e8bb5103d8217634c ++
      wordBlock 18 5 0x231a298e93391216e506cca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m3216.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨319,
      wordBlock 18 60 0x96e53322e0ed843ba20f6883daa14c0c53a41511056f115e5063a51911065ad8c0ba3ba28f68a50339686e5d9499216648d9b0b73712ced875233d4d935674d5b4756f1d8d9364850cb383baa173c4675cd4d30635c19572322e968ce5a8196b465af1972066c85cdc0b3761d4c4f614cd8d7252339ab2b6285d9d30559498a37628dd8d33671a ++
      wordBlock 18 4 0x1b46863ad1b32a5394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m3216.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3216 : BetaIrreducible8Modes.m3216.Ranked models[3]! BetaPrefixes.p331 90 120 :=
  (((((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows3
