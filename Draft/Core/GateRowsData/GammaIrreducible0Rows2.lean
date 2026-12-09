module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible0Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible0Rows2

def input0 : Chunk := ⟨24,
      wordBlock 15 60 0xca81a06b4606d0d61d0cca59d0b4226884eb95e573d46a2e162d2eab6198c885916b4066ac561d2c3a991135467182e319d713ae67a5345d2aa25654ad6963071c2e40cca899e37462ea5a61dce309d70dd54c33b90374616a5c6702d1a9e535331a7036052c62640ad139a31352eeb0d ++
      wordBlock 15 7 0x163473c45540ad6d5e46d2a6380⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible0Modes.m292.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0xa3674812998d381a803594eb59d7b1b029624ec625c94c1bb8813205644dca85992b401689cd189a97756e6b0d21b045a0c4a18dc392c75b906c21b046428ec556eab256402cc85a01356a7a4cf5ba0b441b0889515aa325c7b3a4034ec6b49d7b3b0096253201644ad009a373526eadd ++
      wordBlock 15 60 0x464a9ec156c316a7a43112e3d84d68a3635a5306e6a4a21d045b88cc15682d2c6050c4e18d835b87250e971d5641ba85c10cc222146628ec13d8a8d854baab95590ad2562dcc88599333816802d1a9aa138027642f299e973d6a81d105c20d9c3b0881511aa2b4464a8d671e2e525cd6a ++
      wordBlock 15 41 0x1652302488916524409961250b0d8f2675503308ca65598ec4732b299d72bd258ae52c36b4b5d56cf17a92cc681cac4740ac662a446722d26b4998b43b25949b46c2e4b60d8cc966258d6c1d68⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible0Modes.m294.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 60 0xa2875546eba6185c7199e688cf15502d3c6040d761d2c42ea88813cca8e054b2b4d58a3338668d2e089d94bca281d70e2220446b294d735ca8c1d334a8235946c61dcb4c18b88332a2e65ad135ac30a08179e365899654102d75630ce289d34c20895d732ca861d451ba698517186669a ++
      wordBlock 15 60 0x82e7062e19844688ae119aa3c5480a916723a2585cd2aa2e74852b58d813b167694ed625b31baa986771c2640dc8bb9e2b40568c2d4b9ab1364e6d0dda845554b4d1aeb4f3ca38d69a314570410e3a534cd75a30d5043061e20828a05978d3626995140b2d586338e275d30c22595cd32 ++
      wordBlock 15 41 0x1d5255c8d0a5a36c789a4694cdb40d689b674d634f2a690ee24284cb8a34165631306970eaa20e5433a8cc11cc242148ba95c1358a89855c2acc5652b0ee644cccb9a10b66a6d4cde05d70bd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible0Modes.m302.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 15 60 0xb4a36b0ed9a6c9ada19b5148cf15502d3c6040d761d2c42ea88813cca8e054b2b4d58a3338668d2e089d94bca281d70e2220446b294d735ca8c1d334a8235946c61dcb4c18b88332a2e65ad135ac30a08179e365899654102d75630ce289d34c20895d732ca861d451ba698517186669a ++
      wordBlock 15 60 0x83170cc223445708cd51e2a40548b391d12c2e6955173a4295ac6bc0d8b3b4a76b12d98dd54c33b8e13206e45dcf15a02b52e6ac4d939b4376a115552d346bad3cf28e35a68c515c10438e94d335d68c35410b965830f104665924204cb09cf242048b295d5b34b6a26f0d202245948eb ++
      wordBlock 15 43 0x5558c4d1b2e3aaa8cd134f28e555c6b2d1d97438b88d31e3a5354b299a6b72cf461915624284cb8b2b1a5c39387551072a398484291752b826b15130ab85598aca561dcccb9b3536a67184eb85ea14173⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible0Modes.m308.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 15 60 0x2aac5a70bcd1a6b35dc9a6134f28e151cab4c56ba438a871729aa5944b299a6134d66b9915626504e60a2c1c9c41ca8e6122c25705160acc60c5c3288ae119aa45848e821dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a28a05540b4f1aec4f32a2814702d3586110e22535cd72 ++
      wordBlock 15 18 0xd2d26b49a524578ea920f5466a9ac135b2ae4835711ae35b4789961134a26969554⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible0Modes.m310.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 15 60 0x9a5a5050a0b15562d385e60bce1ae836506cb93cc279d51cab2d2105420b86150c3a1c5cae896512ca65954d3522ac485090b1328265c4e609ce18e8393883951cc24214ae29a85598c18b8651202a405c8b391d134290cea3304d62ab861984d2a4d329e654702d3586110e226994d72 ++
      wordBlock 15 13 0x1413245c626ce96a0f54740b2920b9440b8f112c225854d28⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible0Modes.m310.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨3,
      wordBlock 15 60 0x9a5a5154a2b179a34dc6cacd97269d4f30a08d450a8a3514ab2c565a430e87150e2e5344a6a24284cb89cc139c28b059b8e4e23984842916122ea5704d42b2760c5c5708cd5202e459cb3328d05959358aca582e711a23c54b0b28a05540b2f169e4d329e6565aad35871129ae595cd72 ++
      wordBlock 15 18 0xbd64668233851b8b28181334bc8665112233647409ad544eaca1594906ae19b46b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible0Modes.m310.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨7,
      wordBlock 15 60 0x88171036236c67296132c28a0b145428aa5558b2d179c365c9975411a8255142a28d472acb45ae3082e107430a861d0e2e5754b29965532cc8ab1214242c4cb89ce1a5439388395210a42548ba95c5350ab31831719aa405480b916723aa6851a5c4d6334a8d361aec4d329e666994d72 ++
      wordBlock 15 30 0xc76a39b8aec504d413420d21da45788cd946d2ca45950c099816313672b107aa1764336889511323365136ac65650aca481db05da0d5c336⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible0Modes.m310.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨8,
      wordBlock 15 60 0x55c906ae199c7889a565054a2a145528ac5968b2e179a4d3c9e61451a8a551cb0c2e187438b9a6a4850997139828b06951072a398484a916122ea570593b062e2b8466a901522ce4754b3328d05958d2e2ca582e711a23c54b0b28a05540b2f169e34d86bb165aad35871129ae595cd72 ++
      wordBlock 15 8 0x4cc0a29a1d44668313c889119b26b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible0Modes.m310.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨10,
      wordBlock 15 60 0x9a5a5150a2a95562cb45e60d77269e504aa385472ad315ae9082a5754b28965334c269acd7022ac4850994139831d06950e4e20e54730909522ea5705160acc619445708cd5202a45848e891d443b8c4c1a5c3aa88675198289855c30cc0aa8169e34d86bb13cca8a051c0b4d61844388 ++
      wordBlock 15 17 0x47a995e483c6694c18d31a085d90cca6b04d6cab820bb46b68f111e265844d28⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible0Modes.m310.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨14,
      wordBlock 15 60 0x71c2e399d353aec75dd5142a29d550aaa75552e98dd72bae78c23186e388c7158e3734e6799cf3ac399b3536a66f02de09d60bd42a2a75e06d29dac1b5896cc6ea2618dcf05ab1364e6d0dda85b5118773ae1a2e775530cee78a618cc519d74bb29a287460ee5a5d74c18b861732d679a ++
      wordBlock 15 24 0x6f456c476a630e968d0e31a8ba5330a707550eaa25d53c3358e0b2a26789d131a31752deaccd612e281c5338e0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible0Modes.m310.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨15,
      wordBlock 15 60 0xd614e099c50b8e071c2eca9d975146a8275052eb8e184c6118c371c4638dcd399e733ceb32e6842da85bc0bac17a854852ab8d781b1676b06d98e18dc739a02b64e6d0ada1bb509913354175c2f4aa9c25541ad63604f0cee384628ce089d74bb29a3075046aa8dcb4c18b8617106638c ++
      wordBlock 15 12 0x71d0c3b5a14d176a4694cdb0cde19cc819a06b44de8c0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible0Modes.m310.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨17,
      wordBlock 15 60 0x6302e085c50b8a674d4e9b9d975181a829554ee58dd72bae7850b0a1e182c3078613186e388c7159a773cce79c665cd085b35366e6d42da99bc0b7827a85454e90a5781b167694ed99e39cc8bb9e0b64e6c9dda1bb50a8b9d384ad63604f1c2678aa287460ea08dcb4c4198e3332d679a ++
      wordBlock 15 11 0xf29699b5883c3398e032a0678cd13ba96b52deb0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible0Modes.m310.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨21,
      wordBlock 15 60 0x704ce285d753b2ea8275052a2a5cb3bae38613105620dc61599773ce332e6842d9a9b50b78171d4f50a90a5571af0362ced2a5ac4b6638e7322ee80ad589b2736856d42644cd505c613d2aa7095506b58d813c70990374616a5c628ce089c713b29a3075046aa8dcb4c18b88331c6665a ++
      wordBlock 15 9 0x5176a4694cdb0cde19cd035a26f5853821⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible0Modes.m310.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨22,
      wordBlock 15 60 0xd4b5a96f585b0c5714ce9b9d753aeca8295152aa85553ba6775caeb9e143c305860f105630dc7118e2b32e665dcd3accb9b35366e6d4cde09c753d42a2a74852c59da53b4a96b12d99e45dcf05a02b5626c9dda1bb509c615173c81b9e2b4616a5c7044e38a8a1d183c18b883332d679a ++
      wordBlock 15 22 0x322e30ed6448d1b9aa03ae2794af4b691a5336a701550eb2b56b6b107866f2066445ca81a06b44de89d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible0Modes.m310.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨24,
      wordBlock 15 60 0xd034c615c7038e171ccebb1d775454aaa15552e98e144c4158c231c4638dccbb9a733cce79d61ccd9a9b53378171d4eb0690a5781b4a96b06d625b31ba89863722ee80ad589b273686ed4461dce309d70dd54c33b90374616a5c618cc519c1138e275d2eca6e5a5d74c18b8617106665a ++
      wordBlock 15 7 0xc889e96d176aa815ad2b5b6445⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible0Modes.m310.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span292 : GammaIrreducible0Modes.m292.Ranked models[2]! GammaPrefixes.p31 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0)

theorem span294 : GammaIrreducible0Modes.m294.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input1 (by decide +kernel) h1)

theorem span302 : GammaIrreducible0Modes.m302.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input2 (by decide +kernel) h2)

theorem span308 : GammaIrreducible0Modes.m308.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input3 (by decide +kernel) h3)

theorem span310 : GammaIrreducible0Modes.m310.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input15 (by decide +kernel) h15)))))


end Seven.GateBits.GammaIrreducible0Rows2
