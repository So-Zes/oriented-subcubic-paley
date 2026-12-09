module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible7Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible7Rows21

def input0 : Chunk := ⟨346,
      wordBlock 18 60 0x3aa20ea89d41db6488d9524b1aa2f688da3336e5132664ed853daa5634562445ad316b5ccc0bb3266cd2a73b61d41d35113d5207608dd8533635c2c0acbb032f0acd99537654e01e3ab3933634e0ad5035560d5599557655601e5891b3163cd40f3903d40d75885d8918b5002ee90eb184e10158405a10169595a56f30add4c0f611a2d0acea1e ++
      wordBlock 18 1 0xdd92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible7Modes.m3108.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨347,
      wordBlock 18 60 0xd41db5500d94036a892f6a8dd944c0b932664dd853b61549d156f1599116b5c5b11336a9cdd875074d444f5674d5a076485d953366cad9c0b6b1a2c0acbb03350d4dd9538078eace4c0ad3363548d55d955807962465a87b3163ced8f5485d8078b50035400d7124f1813d6459d273300d4a03611bd8a036303d9a24bba235e51674cd8570ea1e ++
      wordBlock 18 6 0x36a04e6894dd915270549d95792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible7Modes.m3108.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨348,
      wordBlock 18 60 0x2f688bdaa3765136464dd853daa5b1116d4c5b57350f1d52075681d5bc7608dd8d73654cd9a17691a2c0acb9032f0acd48536654dd9539078e4ce39b39302b4e0ad503555e55599557655601e5991966cecc58f3903d40d75485d5a1758852d0b4b500354013c604f591567659d25695bcc2b73300d4c03611bd9a25681dcc2a7611a358d75285 ++
      wordBlock 18 9 0xdc8035a05635c39a253260549016240cd2a0b62e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible7Modes.m3108.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨349,
      wordBlock 18 60 0x2dea8da3339b2932664e0b956d1585716b4ccdc0b5074d5207635cd92376685d9c0b691a2c0acbb0335214e41e39338eace4c0ad3363540d55795589196a1ecc58f5035d52175685d807b66ce2ee90d63635c48d792558d95670559d958405611967495a10330adccd935280d5c43611bd9a20b42e4e11b30a9ccc0b5303d8c08d63535e54ea1e ++
      wordBlock 18 4 0x35a04e68539a24b7a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible7Modes.m3108.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x873461d1088bc896d625c48979226c6c9b5c29bc4ab612ae90c488312a0c5ad31b28cb4b45b59181b4644119184656d1d94499d926f14a56d2c6451b294749536aa1b5c8734a1d94888da22f68ad862da590bda4a8992b264cad329d116a98b46894a926d64a6f22a990c67632d3116d1472b526f24a4694689536b21b598744a2b1b8b68a4274 ++
      wordBlock 18 48 0x26c4d266693234a6662a999468d532361b1390eb0942e29074c42b46079281d520ce122e888d64233930ac94ad2ad8cc48d312b4c4c931bd9191b466491dad4a46d46f6876b6227688d922b63936b4a4702a980ab1a2ae88c470316b11959519d1468851d3148a884c621ca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible7Modes.m1650.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x476511dac498d9267649bc5281b4b5912da5518d9467651b2946f251d254c2d536a9901e642b59910666499b5c680d5a9186a991aba4700cdc0ad706b5ca8972d2e901ea446e94a8a76529daca80d6a076a83daa11bab696c0f6b1326cdaa45aa51ca9663459ad16a3cac54c45b451cad4a4692da251a254cad66d65a91a72d32915ba856ec549 ++
      wordBlock 18 40 0xa9076c42b6a9829518a7441171246449191b4a46d9b1b6a86e9dada807ac4a9b12b6c5ad472a1467451a214888522a198d66abc5c1ac723c9ca7472b2a915ca7346a0f2a9586ad61b01d2c14b45b59181b4644119184656d1c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible7Modes.m1650.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0xb152c15ad0634819100656c1992089802918109c044a81132445498686e1b5c876521dac88982227088bda2a1b8ad662da590bda4a89930b64daaa40ba9d12a76b2a01da81daa11bab192ada5b00aec076b03dac4a8b36aa2b1a8b46a9159b1532cd4c050b414a90606c22360a4684236109d21b1b86d662b1b8b68a427492d32915ba52a6a15b ++
      wordBlock 18 42 0xb11d21b138744ec0f21123622768ae924276a40ae90ada46b694ada76b6c0adb06b6c4adb32b4122e05564181e0634422f208e88241d0a074423310eb0454c116b0483384c421318872a61cd18744222f288c622b18a45729cd1a9586ad61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible7Modes.m1650.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0xc5aa7211ac869723a5d06ab474cd1ea9902e66441999266d71a01d680d5a9186a991ab596ad85aba4700cdca89a407a94a8a734a9d12a76529daca8076a035a81daa0f6ab192ada5b00aec033b1222c4c9b36ab101ec446f1712c846f2270c8d9326f1d02b74689d1bcb474966345a0f26a3ca9559b153323a2d0eb19b59a456ec549b36b323a4 ++
      wordBlock 18 46 0xab1831710d1a21991b6656d9a1b66c6da81b6a56daa1b6ac6dab63a50b695ada72b69dadb12b6c5adb30b6ccadc89db22f6c98db2676d08db4276d0bdb4636d19db46f666359a0f16abc5c1ac72329c8f272b2a915ca73469d5ca9586c074b152f1159c4e5313ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible7Modes.m1650.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0xd1ea814a8056b418d20644019180656c1992089c0295b109c04488113244549116b61a1b872b61cd2876521dac8898222f68a86e2b598b696427090bda4a8992b264b4b930b7101ec40bb10adc446f115bc5b5b1712c846f2364c9bc7402bd02b62b1a8b46b27a2d0eb0142d052a4181b088d84236110b61b1b8ac6e2da2909d24b4cc5b474274 ++
      wordBlock 18 35 0x242a8c85662ba48b1932076c99db4076d19d8122e05564181e06344195909074281d108cc43ac11530483384c421ad1872a61cd18744222f288c631159c46b31394c5e53211ac869723a5d06ab474c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible7Modes.m1650.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0xc4e5313acc846b23a5d06ab474c250b494a825b5897122686c9b1b26d70aa1b2ac6cab612ae90c488312a0c5ad31b28cb4b4606d19104656d1c2d4765126f14a06d29184a56d2c6451bc94c2dc407b102ec446f115bc5b5b201dc846f2260c8d9326f1d00af40add1b28c67445aa51ca9c8e8b27a225b44a676319d91cad51a254dacc46b741ad ++
      wordBlock 18 34 0x2a998a41d46079281d4a1c14833d1a20c4ad31324c54932b2518d2466491cd2c83db2276c8bdb4035d09db42f629180aa602ac68aba2316b0c670465654688522214ca85353310a9c456711ac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible7Modes.m1650.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0x2ee90d50035b44d6f135c48d79239234e6ca3ac6ceb4c3ad7138404e4093c644f5913da24f6a956d155bc558405644d5d9459b2967495a06d68405a56e32468c99a3b618f68a3daa949d2528094bda5cd29765262809a86e6a899ab266b5c3911958858cc0e3b032d100ba64359d8e44039b393cad562015d9559a2568808cc023b6394c025d12 ++
      wordBlock 18 36 0x39324e6c93ad6558d2566495d928cd923b648f6b0b42b2d118b646350d4d7953a8793c2b4f58d563555a05681e5a2156c858f0ae3d02948d6530396c0e5c859887a6a1e9ab3a6d1a2d2a4b5002d6b4bb61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible7Modes.m1650.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0x4f6893daa558d9567655b4556f15644d5d9459b2967495a06d69025a469695b6c0b9b0ad6e201b9026e991bba4740cdd8407640dd99278075e8407a201e9027a469eb4cac0bab500af192bda2b41dad440b5206dcd2b744add94b8076e440b9326e50057215e0ce7ab3ab163af58d3cad5620166896e40dbb6378079eac9b40d6d485b7656e01e ++
      wordBlock 18 38 0xbb462d4704e2a1b163559d13dac56441d9107a401e9187a46dea1bad2a2b5adb520136a94e0ad3ca94f58d56355620566465a07968855b2156c8d743c5d19576bc6b561af586e446b9532ed4cbb57139024f0b53d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible7Modes.m1650.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 18 60 0x1520458d21640c59131664862441923464c91952632468ca023c2d8f2b63da28f6aa527494a0252f69765262809a86e6a899ab266b4c9ad72b02ead2a6b500af192bda2af6aad033b41dad440b5206d500b734add12b7652e01db9236e5000d0ac382b150d4621e1a07a3303af58c52361891a3b6394c025d959891a63009ac6eb02bb5216dd95 ++
      wordBlock 18 36 0xe40058401a10069188c9823ba4949c2b4a8b764ae488148cc583316654641d8f40a528596c4e5d139a87a6b1a9b46abd61b833ae446b9532ed4cbb57032460c99833640d20434a90d6b43902149105274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible7Modes.m1650.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨21,
      wordBlock 18 60 0xcde8b37aad4a1753946c6b5b8406e409ba646ee91d03376101d8807640dd99278075e8407a201e9027aa25eb5cac0bab440ad206b4a9af6aad033b43dad440b5402dd12b8076e440b9216e4c9cc0bb30adcc91b3280ccc033364d40cf5274d4a035300d5c4b611bd856f6244d9a25e0ce7ab3ab163af58f5195d5e55bb637807add95cc0af66ce ++
      wordBlock 18 34 0x7a215ea44ad11aed02d4c0f568176441e81b7a86eb42dad6b6bc2db92233260d48db52f6d58d9d19576345d99576b45daf17a119eacaad40eb561af586e0ceb911ae54cbb532ed5ccc6ab3303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible7Modes.m1650.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨22,
      wordBlock 18 60 0xcc6ab3363cce8b37a2cdeab57940ce9034810d2a435ad0e408527415204591316648624419214648d1932465491a468695b8c99a3b618f0b63da29491252749734a6a1b9aa266b4c9ad73302ecc2b73246cca033300d40cf5280d5b475712d89136689d9b2b67490d0ac5235150d4621e8ec0f57950e40c62469744a5d959ac6f5035d5e4b6246 ++
      wordBlock 18 34 0xcda07668d0c98038400e40058401620065001a10069001a40e32608e9923ba48f1925246949c26240cc98350f6d49c35636d59d859951907464ce1a0763c2b96c0e5b139744e6ace9ac6a6d02⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible7Modes.m1650.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨24,
      wordBlock 18 60 0xcc6ab3303cce8b37aad4a175394d5e50b42d2d2a4b5002d6b4bb612ee90d48135bc4d71239214e50039b28eb1b3ad3138404f0b53c644f68956d155bc558405644d5d9459b2968405a469695bcc0bb30adcca033364d40cf5274d4c03601dd891363003991958855721751952d100ba642ed8cd440359d8e6ce4e201588059a2733a4d807b6246 ++
      wordBlock 18 30 0x4f2a16c1dcdc0b635c39220e4c9563495cd2574495d9259b273260d49c352f6d5bc8b42b2d118d674369d0ea1e3a911382b4f0ad563559919681e5a11968855b2373163⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible7Modes.m1650.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

theorem span3108 : BetaIrreducible7Modes.m3108.Ranked models[3]! BetaPrefixes.p331 132 136 :=
  (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3)))

theorem span1650 : BetaIrreducible7Modes.m1650.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input15 (by decide +kernel) h15)))))


end Seven.GateBits.BetaIrreducible7Rows21
