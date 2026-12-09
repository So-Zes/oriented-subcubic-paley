module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible3Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible3Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 58 0xaaa15562cb45a70d359aee4d309a79470a8e55968b4c61c5438b94d52ca2594cd309a6b35cc8ab1458393883951cc24585160acc60c5c3288ae119aa45848e821dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a28a05540b4f1aec4f32a2814702d3586110e22535cd72⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible3Modes.m388.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 15 60 0x28285558b4e17982f386ba0d941b2e4f309e75472acb48415082e185430e87172ba25944b29965532ce6984d3522ac485090b1328265c4e609ce18e8393883951cc24214ae29a85598c18b8651202a405c8b391d134290cea3304d62ab861984d2a4d329e654702d3586110e226994d72 ++
      wordBlock 15 11 0x626d09aa9985949162230547328ee5282e5c5cd28⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible3Modes.m388.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨3,
      wordBlock 15 60 0x2f3869acd371b2b365c9a753cc28a3514ab2c565a430b861d0e2a1c5ca6894d534ce69acd7324284cb89cc139c28b059b8e4e23984842916122ea5704d42b2760c5c5708cd5202e459cb3328d05959358aca582e711a23c54b0b28a05540b2f169e4d329e6565aad35871129ae595cd72 ++
      wordBlock 15 14 0x105aa6b55330b285652417286e111b635b478928285154a2b169c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible3Modes.m388.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨7,
      wordBlock 15 60 0x8ee5282e5c59415282c5150a2a95562cb45a70bce1b2e4cbaa08d412a8a15146a39565a2d315ae3082e107430a861d0e2e5754b29965532cc8ab1214242c4cb89ce1a5439388395210a42548ba95c5350ab31831719aa405480b916723aa6851a5c4d6334a8d361aec4d329e666994d72 ++
      wordBlock 15 26 0xb972c5d9566466cb0b175630266058c4d9c1440ba85d90cda225444c8cd9612ace5816703b60bb433688171036236c60a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible3Modes.m388.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨8,
      wordBlock 15 60 0x2cb85e68d97265e4d3c9e61451a8a551cb0c2e187438a871729a25354aea9a6734d66b84d7324284cb89cc14582cdc6951072a398484a916122ea570593b062e2b8466a901522ce4754b3328d05958d2e2ca582e711a23c54b0b28a05540b2f169e34d86bb165aad35871129ae595cd72 ++
      wordBlock 15 15 0x82d535b28585330ab92199c3708d6d1e22635141428a85154a2b165a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible3Modes.m388.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨10,
      wordBlock 15 60 0x9a5a5154aab165a2f306ba0d77269e504aa385472acb45a63082a5744ae995d52ca2594cd309a6b35c08ab121427306950e4e20e54730909522ea5705160acc619445708cd5202a45848e891d443b8c4c1a5c3aa88675198289855c30cc0aa8169e34d86bb13cca8a051c0b4d61844388 ++
      wordBlock 15 18 0x84f175642ec866535b273159cb05da206c4e88a51182a3c4cb08961331aa6754d28⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible3Modes.m388.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨14,
      wordBlock 15 60 0x75d8ebba8a35450a8a7554eaaa5d31bae575cf0a16182c3078c23186e388c7158e3734e6799cf3ac399b3536a66f02de09d60bd42a2a75e06d29dac1b5896cc6ea2618dcf05ab1364e6d0dda85b5118773ae1a2e775530cee78a618cc519d74bb29a287460ee5a5d74c18b861732d679a ++
      wordBlock 15 11 0x15cc6ea9e789cf1ba16b4a16a9c7140e299c70b8e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible3Modes.m388.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨15,
      wordBlock 15 60 0xd738c509c1338e071c2eca9d975146a8275052e59e184c4158c371c4638dcd399e673ce679d665cd085b50b7817582f50a90a5781b1676b06d98e18dc739a02b64e6d0ada1bb509913354175c2f4aa9c25541ad63604f0cee384628ce089d74bb29a3075046aa8dcb4c18b8617106638c ++
      wordBlock 15 7 0xd4a6e0a650dcc15a3034a16b0a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible3Modes.m388.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨17,
      wordBlock 15 60 0x765d4606a0a5450a8a75542aa9dcb1ba6775caeb9e142c287860b0c1e184c61b8e231c5665dcd399a773cce79c665cd085b35366e6d42da99bc0b7827a85454e90a5781b167694ed99e39cc8bb9e0b64e6c9dda1bb50a8b9d384ad63604f1c2678aa287460ea08dcb4c4198e3332d679a ++
      wordBlock 15 10 0x2ea9ea0cd4b7ae718c0b8217142e299d353a6e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible3Modes.m388.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨21,
      wordBlock 15 59 0x17053305689b7042e285d975414a8a972cf0c2620ac61599773ccb32e6842d9a9b50b78171d4f50a90a5571af0362ced2a5ac4b6638e7322ee80ad589b2736856d42644cd505c613d2aa7095506b58d813c70990374616a5c628ce089c713b29a3075046aa8dcb4c18b88331c6665a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible3Modes.m388.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨22,
      wordBlock 15 60 0x618ae299d353a6c75d4ebb1d975414a8a75152aa85553ba6775caeb9e0c4c287860b0c1e30dc7118e2b32e665dcd3accb9b35366e6d4cde09c753d42a2a74852c59da53b4a96b12d99e45dcf05a02b5626c9dda1bb509c615173c81b9e2b4616a5c7044e38a8a1d183c18b883332d679a ++
      wordBlock 15 19 0xf295e96d2c4aa875adac29d943b2a7660ee0a5c54c5898e0b20664c5ca81a26f4cd6b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible3Modes.m388.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨24,
      wordBlock 15 60 0x630ae299c7038e674d4ebb1d775454aaa174c7061620ac6118e231c6e65cccbb9a733cce79d61ccd9a9b53378171d4eb0690a5781b4a96b06d625b31ba89863722ee80ad589b273686ed4461dce309d70dd54c33b90374616a5c618cc519c1138e275d2eca6e5a5d74c18b8617106665a ++
      wordBlock 15 3 0x15ad33c6e85a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible3Modes.m388.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 15 60 0x5732b3956b040ed89d11dca3c44789971734b4a2a95562cb45d78bcc1b2e4cba9e61451a8e55968b3d56b8430e87172ba2594cbab996735c08ab132e27204e609d4155831d083951cc245d4ab095812b828f083170ea22b848b3919123a2478115e41eb06acaa81aec4f32a3821c44d72 ++
      wordBlock 15 14 0xd29a5994d4d25ca4c5cab39a1a466cbab1a5b42ec9ad94cc2ae4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible3Modes.m390.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 15 60 0x8c651dca3c44a8b971734b4aab169c2f306ba0d97269e4f30a28d4d02d315ae1082a1a4438b95d12ca65d5cd359ae0455890a121c262c4cb89cc13a831d072711cc2419484290c52b827a15663062e1d44570901520ca445c8c891d135291d041ab8a905540b4f1aec4f32b4d61c44d72 ++
      wordBlock 15 9 0x189b32a06870d4e1cec426ab29227445a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible3Modes.m390.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨3,
      wordBlock 15 60 0x88db2e2e63514552aac5a70d359aac365c997534f27194f30a0854d02cb45a63082a1c5ca6a965331ca659cd3522ac487098f132e27204e60aac16ae39388e6120ca42148ba91d52ac27a15662b4760c5c66a9015222e455c8b394e64578e5623a0563319c8aa8169e4f32b4d61c44a6b ++
      wordBlock 15 9 0x1a1c423a8cd5398aa215742b292035c0b3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible3Modes.m390.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨7,
      wordBlock 15 57 0x474a8ee52e2ca68169c2f3069acd74269e4f30a3954d02d315ae10d221c5ca6a95d134d66b8115624284870916131627307271072a39848329085218a4654ae09e85598c18b8ae119aa405482a9065222e4744d4a31a08e822a415502d3c6bb13cca8e05a6b0e22535cd72⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible3Modes.m390.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨8,
      wordBlock 15 58 0x119b26b64e6301ce059c0ed89d05050a68169c4cba9c653cc282151cab4c65744c72996734d48ab121424584c78997139027305560b571ad4393883951cc242148ba919523aa5585662b476335482a915722ce4744a7322bc6340e562b198ce45540b4f1aec4f32a38169aca6b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible3Modes.m390.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨10,
      wordBlock 15 60 0x88db16222d446b68ee51e223c4cac896132e2e6154c6a9a5a5050a2a94d034d66ba0d9728215146a39565a2cf55ae10c3a1c5ca6a95d12ca65d5ccb39ae04850916132e27506b51072a42148ca95812b8418b875115c2335482a9167232247448f031a083d60d59aec51c10e22535cd72 ++
      wordBlock 15 24 0x4d689dc0bd4266592e5262e4d44d0d21d846ace96a22445e08dc135b2ae055c8b19565240ed85e10dc2214c46b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible3Modes.m390.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨14,
      wordBlock 15 60 0xd085a16b460695ad4b7ac25c703962a8a75542ac8dcb3bae583130a16183c5998c371c4665dcf32c59999736426d0cda99bc0b7a97602f50a8c9d781b167690ed29dac4b5e96c06e4260cdc8bb990b5626c84da0bb4376a16d5a660cf58abc8d883c88bab318a33b29a30772d3062e65a ++
      wordBlock 15 5 0x56b6b0a7664f142650d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible3Modes.m390.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨15,
      wordBlock 15 60 0xce95a26f46068c5d439aa3354e30c56302e085c533b2ea1894606a0a5550b86974c6eb960c4c307882b166630dc711986b34e332e6842da99bc0b7a16f52ec0690a5431af036b12d80db11b663833710e680ad589b23364e6d05da1bb5299835234d035ab31c113b29a3075047062e20c ++
      wordBlock 15 14 0x28ab5a31d99ae885e96d176a66d4e0ecc1e19bc98b9337282e548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible3Modes.m390.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨17,
      wordBlock 15 57 0x56b6ca81a10b4ad6a5ad538e299d353b2ea8a75542ac8dcb3ba6381170a16183c4158e2330d665dcd38ccb9a10b6426cd4da99b5737816f42f50a8c9d781b167690ed29da73b663887322ee642d015b23364e6d1dda85b56abc8e445d034c519c113b29a30772d3106665a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible3Modes.m390.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨21,
      wordBlock 15 60 0xaca55c46b98d811b0a76342e6a619bc81994372a4674ad137a83350e6a8cd539ac25c10b8a671c0e8a5d353aeca829514eaa85c34ba6375cb105630dc711986b34e67996842d989b3536a66f42e0aa90a5431b4a76b52d88db31c439a02b6466c9cda1bb529a14d234d034e08aa08e20c ++
      wordBlock 15 21 0x30a66c55414e98b5a34c21ba52b60e30ed6444ca999d0346d7742f0a9e353ca4a2ed4cdab08d631⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible3Modes.m390.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨22,
      wordBlock 15 60 0xc701950342d689bd285a56b52d6a5bd538e085d14ba6a75d8ecba8c0d414aaa15646e59dd31c08b850b0c1e65dcd399e6599734216c84d989b3536ae6f02e0a9ea15193a4295e06c59da43b4a769ced6a5b31c8bb990b64e6d1dda85b569a14d791c88ac519c113b29a3075046e5a665a ++
      wordBlock 15 6 0x1e96d540ad6d660ee0a5cd4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible3Modes.m390.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨24,
      wordBlock 15 59 0x145da97a5611ad695adb266e8c5d284e299d14ba6a765d451a8c0d414a8a772cf0626183c61b8e218b3332e6842d989b3536866d4cde05bd4b82a76034852bc0d8b3b4a76b12d6a5af4b6037213066eac4d909b417686ed42660cd0a5eb15883d598c519c113b29a3075046e5a60c5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible3Modes.m390.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 15 60 0xc61b916b32ee69cd019ab1487411982aa05a78c0a189c35d874b8eab217043308885198a79951c0a975572ad35628cc8859c0b46a6a84e089d94bca67a5d03a20b84388881511aa359c78b94d735ca8c1d331a7035046b29d6b3b0296312e5a60c5c419902b2a1665ad139a31352eeb0d ++
      wordBlock 15 60 0x35da6cb534da79b5148a39169b3aed765b0c261c4cb2d9a6d35daebb679b28285558b4e179831d86ba0d971c9e473299753cc282151caacd5698ad706302cca5a113821714ce9a9d973d4684150e2e2b9466b94d52ba2659cd70a1894606908d414a8a75e0ec5a5cb3ba6383130a1620a ++
      wordBlock 15 36 0x2ca6b29a586915624284cb89cc189e41ca8cd51cc242148ba95c1570332e6a8cda9a0b9418b88d715c23354788901522ce47458b3b4a76cc722ee8c5da1a5148aa9169b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible3Modes.m396.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 15 60 0x86610dc223444e88b11182a3b9478a96172e2e6354d2aa16745ce95a52c4a7095506ac0d611ad635cc6c09d853b3077052eaa605dc33b8b131c2640dc98b9437305678ad0b5a30b4a16a0cd4b9aa708cf18103a5885d51102a59670cd1a5e5140eb88111aca99a5651b187951744d6b0c ++
      wordBlock 15 60 0xb021634ee8a615dc60990232a6e68ad105a30f52ceb1c213c43b8897146829d05958bab189832a06660d2e1a9c382873b0eaa205d426a8675170233046e09ac5398a8985330a885570ab99594ab395877312e644cca999a335296a82d605c6139427442eb85e113c6a7a5501ae059c173 ++
      wordBlock 15 60 0x69d2ea85e7542b08a1114a23854732941744ce9ba5771b2a7715304ee58dce15a66b5ce10eb235c50a0bcb181831346c70e8a1d5542ba867911823344ce2a061530aae35acac6b991033a66882d515c413a61795503ce0bac230885111a6345478e959732aa879d304a70d5106b38d6b2 ++
      wordBlock 15 53 0x15a852b10bc0b6b1dac56b2ad856d2b90280571bca5a5cdaaa06749d2a40dd94c03b8913242e6cad235ad70c091d524448ab91a14bd2d88131e2691a5540ad6d5e471c0681ad181a96f56615282c2c6140c2c1c5438d88a8115828585542b09583732e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible3Modes.m410.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 15 60 0xa16748d295a52c4ab035846b98d791b0a7620ecc1dc14c0bb8b13222e4c5ca1b982b40d685ad285a83354e6acc22dc55a0b4b18d835b8725106ea3b04f62a361590ad2562dccc99a00b8027642f5aa0d9c3b08ad1192a525cd6aa3674812a00d7b1b127725306ee204c89b992b4016adc ++
      wordBlock 15 60 0x889b1eca9d853b4ad235a5ac01e405d1b1a36b525ea4c213c44b88af14e82eac6340ca8199835387050e561cec40ba83d509aa2e046e08e81398a9985442ac655ccace5625cca9998333466852d4a5ac0b9427442f089e353d6280d702ce0d5c37089d115222c4460a8ce51dca5c5cc6a ++
      wordBlock 15 60 0xc70995033c4e78ad137a96f58490ae223c56a0b8b1a1c385881d508ea63152b0a865632b0ae66cce109dd0bc6280e702ae17845a88c652a2e6155073a5e95406b88d843b327735308ee284c99b94173a5695ad5184378c4818933ad886d5190232655b2c819ab435697a44f4960b5c448 ++
      wordBlock 15 60 0x55490ada384c70e203c40b8eca1dac403a80d55acab615b4b00ae019c6ca8de52d2c8cd946d2cac6048d2d9a5c3a5a75510bb22244d629ad944c289b54b6ab856522ca561dce301c613ae17a5b03b60bb4336881311b635b478a96132c2e6954d2da2ed4cdaaa05541ad6d75530cee380 ++
      wordBlock 15 2 0xe2aaaa3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible3Modes.m412.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 15 60 0x86610dc223444e88b11182a3b9478a96172e2e6354d2aa16745ce95a52c4a7095506ac0d611ad635cc6c09d853b3077052eaa605dc33b8b131c2640dc98b9437305678ad0b5a30b4a16a0cd4b9aa708cf18103a5885d51102a59670cd1a5e5140eb88111aca99a5651b187951744d6b0c ++
      wordBlock 15 60 0x6440d515e96417588d31e3a9c356b2b0219023461ea59213c43b8897146829d05958bab189832a06660d2e1a9c382873b0eaa205d426a8675170233046e09ac5398a8985330a885570ab99594ab395877312e644cca999a335296a82d605c6139427442eb85e113c6a7a5501ae059c173 ++
      wordBlock 15 60 0x8d6d1e223c4cb099a5b4cdab2956b4ad6d63030cde540d137a303462ea5ad4b7ac2483715282c2c6160dce1c6c416a8ac13b8a8585542b09583732e669d2e609d50bcea82670ac22944732941733aa899d374a9835dc6ca9dc54c13b8d132c6e70ad335ae70875989a3aaa867919a2ae3 ++
      wordBlock 15 60 0xc5818d031a164c0ce1ba5034cc6b9b2a5870411baa8595440ca89ac33aa2856513ae30452c3ae696146e28e345ca199c334a2ea9a21d8466ca3696523024626cc4f1a5b3a5a7540ea921764332889119b26b65136a96d5702ae45948ce01a36bca47a52f4b6076c172866d1026235c46d ++
      wordBlock 15 29 0x22e686e71634a97185b33366a791bb273550baa665836b3407280e601d5342b389db14b639b4c6b98db44daa6054c4ab016602e29e09c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible3Modes.m416.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 15 60 0x81db05da2a446b68f132c266944d2d29505b58dae26f15230b69613844a8969736a884f14e82a505d58c28185832a06660d4e1cec426a8a8115822e046e09cc542c29985732b396035c2b086e113a228445288b111dca5c5cc6a21dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a ++
      wordBlock 15 24 0x454c8ad11ba2735533aaa9215b44e98a1b14a62c4c58d8e1331acc681a5b3a5a75490cda3a04d6ca96d5722ca4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : GammaIrreducible3Modes.m418.check models[2]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 15 60 0x594903b60b94176866d1026205c78996112c2a6944d2d203c40b8c8819183b2876b1378a91856c2b696015c033225c53a0a9416162eac6660d4e1b9c382884d517027314ee2a661510aa995542ae65672c0b389d1142229445888c151c2a399477294172e2d0cea3304d62ab861984d2a ++
      wordBlock 15 31 0x54b915a299d5548ae62159c2f089db1436294c52d8b1b1c3a545cc2a21da6048c09981631a074b4ea920f542ec889111323364740a26d5702ca1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : GammaIrreducible3Modes.m418.check models[2]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span388 : GammaIrreducible3Modes.m388.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input11 (by decide +kernel) h11)))))

theorem span390 : GammaIrreducible3Modes.m390.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input17 (by decide +kernel) h17)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input23 (by decide +kernel) h23)))))

theorem span396 : GammaIrreducible3Modes.m396.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input24 (by decide +kernel) h24)

theorem span410 : GammaIrreducible3Modes.m410.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input25 (by decide +kernel) h25)

theorem span412 : GammaIrreducible3Modes.m412.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input26 (by decide +kernel) h26)

theorem span416 : GammaIrreducible3Modes.m416.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input27 (by decide +kernel) h27)

theorem span418 : GammaIrreducible3Modes.m418.Ranked models[2]! GammaPrefixes.p31 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input29 (by decide +kernel) h29))


end Seven.GateBits.GammaIrreducible3Rows0
