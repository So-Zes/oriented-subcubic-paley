module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible4Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible4Rows1

def input0 : Chunk := ⟨8,
      wordBlock 15 60 0x88db22ce539ccab9a5a52b8b6816d4323c6d60daf1d9044ca89d548ca91d56b100aa139427389564278857111e225c53a0bab195032b06640ccc1a9c382870b0e6a1cec40ba81d508ea13545c09cc54ac29985442ae65632ace580d701ce055c0b389d130aa635115e31a072b158cc672 ++
      wordBlock 15 16 0x24284e409cc15582ca46048ea92224466c8e612ac26b65136ab9168ec429⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible4Modes.m444.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨10,
      wordBlock 15 60 0x82e505da1d4442988d711b633546b68f111e2641548b3919123a24784ac8961334b481616d02da876a1132a6f04deaad8201546c88de136a26d5912e29d056a0e0a1c2c39a873b117022f046c08dc1510ac6559cb01ae059c2f086e1132227445888b511dca5c5cc2a98d4634107ac1ab ++
      wordBlock 15 38 0xb97185345689dc155242b689db14362c4c70e90d521ae4b8498b95672e225c4cc6d99d046ac916132e285851b4b29181235a874b50bb2224484291952b026b654c6ab9165240f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible4Modes.m444.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨14,
      wordBlock 15 60 0xda1bb50b6ad3901720ced89db33da9a9075212b7a5901bb23764f1216245c9099b33366e905d6b4c4b994332a6668ccd99a80b5296b02d6a5c213942a1674a1295a52c4a5e95406ac0d843b0a7660ecc9e05dc5098b13262e4cdca0b9437421685ad285a5699833d62af23620f222eacc ++
      wordBlock 15 9 0x3ca4a1e95adad29daf4c2b59e274606a5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible4Modes.m444.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨15,
      wordBlock 15 60 0xc19b866f182e380ca919a3344de8c5d613b273682ed0dda94e405c833da17b5340d2c80d911c035807324666cccd9ba4175a5312e654cd405a94b5816b52e885dd0bc22a5895406ac0d611ac635c46b98d983b8298b13262e4cdca0b9437305674ad419a8735466a9c660d48d340d6acc ++
      wordBlock 15 24 0x6e536853260658861dac6a591133a06d4cde05bd0b7a97180ec05e96d176a66d4e029c1d811b1816b12e88dd52⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible4Modes.m444.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨17,
      wordBlock 15 60 0xc8199503321668cd137a96f58cec8cd939b4776ad3242695cf686921d273bb23764f00d601cc4858917246691dd6b4c2b989732a6668cd4a5ac0b8427284e885dd0bc2278d541ce859d2b4ab035cc6c21d853b307664f02ee11dcc15a10b42d6942d2b5a83350e6a8cd5395e47222e81a ++
      wordBlock 15 18 0x35cdb6a67958f4b68c9d380a707510eb5a56b6b487694ed39db31baa5866f10e6380⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible4Modes.m444.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨21,
      wordBlock 15 60 0x6cd4da99bd0b82aa2ed4cdaa18d811b1a1694ed6a5b11b66374470cde21cc8199523346689bd919b273686ed4a6052c0a99313da1a06340d2b6a5911c03580732466b4a654ce885dd0bc227854f189e355611ac635c46b98d853b8297353286e60ace95a83350e6a8cd538d0a691a681a ++
      wordBlock 15 19 0xf1b69b85376ae6d5ddaca95c53c1378273086e29ccb11a6634cdea9bd736c3b59d0346d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible4Modes.m444.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨22,
      wordBlock 15 60 0xb4e76b52d98e15ac3378e032a06642d137a96f58cec9cda3bb50b6ad302964c4d2ba921d273ada9764f1216245d23bad69857312e668cd4a5ac0b8427284e885e113c2a78c4f1aa839d0b3a5695606b08d731b087614ecc1d993b829735302ee11dd085a16b4a1695ad538d0a6bc8e445 ++
      wordBlock 15 14 0x32c06983d331ae6d91132246d5d4e0eaa05652ad6d6342d21da53⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible4Modes.m444.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨24,
      wordBlock 15 60 0xda0bb4376a130296054c989a433901720ced89db33da9a9075212b6a56f4b203921336666cdd20ac4b994332a6668ccd99a80b5296b02d6a5ca13a217844f0a9e313c6aa1674a1295a52c4a5e95406ac0d611b0a7660ee0a5cd4c5098b13262e4cdca0b94374a133066852f58ac41eacc ++
      wordBlock 15 23 0xf3b6e29e10d6f52f4b687a5380a707594ab5b5781b0256342d29dad4b5e96c07066e305ca819e2746068c5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible4Modes.m444.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 15 60 0xa1674ad29625383ab035846b5a5731b023614ecc1dc14c0bb8b1320664c5ca1b982b42d68c5d285a83352d6a9c21d04660c0a189c3a5c75590b8219844428cc552eaae56442ce05a353542794cf4ba0744170881511aa359c78ba6634e06b29d6b3b02963132056542d139a31352eeb0d ++
      wordBlock 15 60 0x8cd72c368b85211af0762d2eab6198c8b59e2f4066ac5213c43b089714e82eac6278ca8199835387050e761d5040ba84d50cca2e0466a8dc1398a9985442ab815ccace5625cc88995333466a52d519ac0b9427442f089e353d2980d702ce0b9437088d713a22c4460a8ee51e225c5cc6a ++
      wordBlock 15 60 0xd939b434a76152e2c286558d4f1b9845ca9cd53b8285d5332ae61610ace060d4c4a5ca33981754cf086159c3728b171dc25054c6b99d142d2898d4c4ab075852cc0dc53c0b58273162e342c9899833386e85dd4144540b2998ec393c83811ccab35594cc3a1994b42275caf51a0c44572 ++
      wordBlock 15 31 0xc08a808e00c273051b4b2918123a5a754911225705136a96d5722ca468db0cda204c46d8d6d1e2640548b391d12c2699b56b6c337a26f52deb09⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible4Modes.m450.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 15 60 0x86e113a22b845888c1519aa3b9480a916723a25c5cc6aa167485295a52c4ab035846b98d781b0a762cecc1da53b5896cc6e0a605dc5899177262e50dcc15a02b42d6942d419aa735626c9cda1bb508aa8169e35d89e654702d35628ce089d94c38894d735ca8c1d411b9698317106665a ++
      wordBlock 15 60 0xa287451aaa85551bae575d30c1e185c7118e333cce79a213c44b88ab1214265c4e60a74175631d06540ccc1a9c38287270e76205d41ca84d517023704730908522ea5704e62a661510ab315732b39589732a6665ccd19a10b5296b02d9a9b5337817284e885e113c6a7a8501ae059c18b ++
      wordBlock 15 60 0x25d84d58b971a1449ca94c529aa5984b32988562eb0a66e52dcba174486a90d725c24b9498893172ace6055053b5676ad2dc0db83c21b9d0b6056c0cd8b5b1776626cc528a05154b2d165e34d669b134ca69e5140a28d65a2cb5618ac319c7038e275d2ebb2184430e96532cae6994d35 ++
      wordBlock 15 28 0x45491426675125c4962a4c2005c268925443b88cd9898313685d90cea330466d03b60b9c46888db604f0cde40dca81a303461129e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible4Modes.m460.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 15 60 0x86e113a22b845888c1519aa3b9480a916723a25c5cc6aa167485295a52c4ab035846b98d781b0a762cecc1da53b5896cc6e0a605dc5899177262e50dcc15a02b42d6942d419aa735626c9cda1bb508aa8169e35d89e654702d35628ce089d94c38894d735ca8c1d411b9698317106665a ++
      wordBlock 15 60 0x618ae381d76430e965334d68a35550bae5860f1c46799213c44b88ab1214265c4e60a74175631d06540ccc1a9c38287270e76205d41ca84d517023704730908522ea5704e62a661510ab315732b39589732a6665ccd19a10b5296b02d9a9b5337817284e885e113c6a7a8501ae059c18b ++
      wordBlock 15 60 0xd4b7ab3094e129e25d84d409ab15982e5c685127024e54a6294d52cc25994c42a5c162eb0a66c42d889b94b72e6e8ce1a9dc0c2e890d521ae4b849729311262e559cc0aa0a754c6d08da14b5676ad2dc0db83b989843714e6742d815b03362d6c5dd989b314a2a965a34d69a79451acb4 ++
      wordBlock 15 60 0x8a531c2639b4a8b99db3436ab85736b9a99d2b4cdea9bd717ae675cded4a2ebca58167ac2c8975770d3166661a21da466ca3696523136696d07aa17643368cd935b289b5948c3b5a14b46d7a5b03b60bb41ab866d11b62a44b099a5b45da91a5336ad6d6302ea9619bca819e2740d689b ++
      wordBlock 15 17 0x11ab42bd03d4c29999034a66e6ce2922a645688d8135327765548b196284c50d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible4Modes.m462.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 15 60 0x86e113a22b845888c1519aa3b9480a916723a25c5cc6aa167485295a52c4ab035846b98d781b0a762cecc1da53b5896cc6e0a605dc5899177262e50dcc15a02b42d6942d419aa735626c9cda1bb508aa8169e35d89e654702d35628ce089d94c38894d735ca8c1d411b9698317106665a ++
      wordBlock 15 60 0xaaa172cee98dd72c189850b0c1e20ac61b8e2332ee69ccf324278897115624284cb89cc14e82eac6540ccc1a9c38287270e76205d41ca84d517023704730908522ea5704e62a661510ab315732b39589732a6665ccd19a10b5296b02d9a9b5337817284e885e113c6a7a8501ae059c18b ++
      wordBlock 15 60 0x90d725c24b9498893172ace6055053b5676ad2dc0db83b98984373a16c5ad8bbb313662941428aa5558b2d169c2f3069acd741b2e4cba9a793cc28215146a39565a2d315ae0c3158a131817042e299c703a6a75d8ecba105430e871729aa5744b29996734d66b850c4a28d4606a0a5453 ++
      wordBlock 15 57 0x27708e6d33a080a149e36a06d59010a6e04dcaa4d6005426b9b11362c876989b313c866d19aa3365948c3b5aa03d2d82ed11ae236cb09a2ed4e02b5b5d52c3379e274606a5b25384a789a813562e5c685127024e54a6294d52cc25994c42b175853372e6e84ee06174486a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible4Modes.m468.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 15 60 0xd137a3034616a5bd4b9ac24875989a3aaa867919a2ae36440d515e96417588d31e3a9c356b2b0219023461ea59233c6040e9621754440a9659c33469794503ae20446b2a6695946c61e545d135ac30a34965134b29ac944d2ca261d6e30dd71c334961934b28bad545baab867b1c3678e ++
      wordBlock 15 60 0x5130a26d52daae155c8b291652b0ed61dcc891913338068dad501aa0b8c275c2eb91e523d2a7a5b03b60b9c17686610cda204c46888db1ada3c4c78a96132c2e6954d2da2e745da99b5380a7095502aa0d652ad635adac095813b181754aeaa619bc33b8e031c26409c81b95033c4e78a ++
      wordBlock 15 60 0x5330a886035c5488c1531a8c09a226881a46b8a1495292c225e58d8c9d1442baa06942d2c225ac4b595d51c0f384690ad25064acb959932b26765c55ba2b827b2a6e68ece1da20887690ee233651b4b29165630246260c4d9a5b34b874b4ea91d5442ec866d0cea22446608cd9358a6b6 ++
      wordBlock 15 12 0x303688da21694ed2c2ca66d612c37694164278e0a2135⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible4Modes.m572.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span444 : GammaIrreducible4Modes.m444.Ranked models[2]! GammaPrefixes.p31 4 12 :=
  ((((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7))))

theorem span450 : GammaIrreducible4Modes.m450.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input8 (by decide +kernel) h8)

theorem span460 : GammaIrreducible4Modes.m460.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input9 (by decide +kernel) h9)

theorem span462 : GammaIrreducible4Modes.m462.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input10 (by decide +kernel) h10)

theorem span468 : GammaIrreducible4Modes.m468.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input11 (by decide +kernel) h11)

theorem span572 : GammaIrreducible4Modes.m572.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input12 (by decide +kernel) h12)


end Seven.GateBits.GammaIrreducible4Rows1
