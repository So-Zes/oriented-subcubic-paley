module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible2Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible2Rows4

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0xc30b8e333cd6c9ada19b5148cf15502d3c6040d761d2c42ea88813cca8e054b2b4d58a3338668d2e089d94bca281d70e2220446b294d735ca8c1d334a8235946c61dcb4c18b88332a2e65ad135ac30a08179e365899654102d75630ce289d34c20895d732ca861d451ba698517186669a ++
      wordBlock 15 60 0xa2e74852b58d813b167694ed625b31baa98677206e45dcf15a02b4616a5cd589b273686ed422aaa6bad3cf28e3628ae0821c74d75a30d5043061e20824204cb09cf14502cbc69b121024594aea9a654502cb56cd2da89bc338e275d30c2240448b291d72cae6995551b4a36b0ed9a5d74 ++
      wordBlock 15 51 0xf4b6e0a6a5b28aa69aceaaa69e5146ab8e1874d3522ac485099713982cac6260d2e1c9c3aa883951982398484291752b826b15130ab85598aca561dcc89999735416cd4da99bc0bae182e7062e19844688ae119aa3c5480a916723a2585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible2Modes.m380.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0x4e62ac656522ce58b1119ca3b94b09971731aa696979a34d69a796ba4ae9965334d48ab132827305160c741c9c41ca8e6122c25705160acc60c5c3288ae119aa45848e821dc51a0c4c1d54433a8cc144c2ae182e70cc2234478a28a05540b4f1aec4f32a2814702d3586110e22535cd72 ++
      wordBlock 15 5 0x199834b675491b826b6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible2Modes.m382.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 15 60 0x44488b811d029985632b291672c0b381db06ae27445088a511622305470a8e651dca505cb8b5146b2d21074b2922ac485090b1328265c4e609ce18e8393883951cc24214ae29a85598c18b8651202a405c8b391d134290cea3304d62ab861984d2a4d329e654702d3586110e226994d72 ++
      wordBlock 15 21 0x211d34586eb14d0159822bc53a0a9416162eac6048c09989b31a06a70dce1c143a5a754907aa135⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible2Modes.m382.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨3,
      wordBlock 15 60 0x3a5a754909aa22446e08e8142c2998816704ce204c77298d534b4d359b2b5046a28e1874cb59a6a48509971398273859b8e4e23984842916122ea5704d42b2760c5c5708cd5202e459cb3328d05959358aca582e711a23c54b0b28a05540b2f169e4d329e6565aad35871129ae595cd72 ++
      wordBlock 15 3 0x604cc281950⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible2Modes.m382.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨7,
      wordBlock 15 60 0x584ab291672c0b381db05da0d5c33688131036236c60a8e151cca3b9478994172c265c5cc6a99d45054a2a965a5046a28d65a420e861d2ca48ab1214242c4cb89ce1a5439388395210a42548ba95c5350ab31831719aa405480b916723aa6851a5c4d6334a8d361aec4d329e666994d72 ++
      wordBlock 15 28 0x32a48b922c4ac3594572eac8cd98123026626cd4e1b9c38287150e761d5240ba83d50bb219b44488899398a7715442aa855722b99⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible2Modes.m382.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨8,
      wordBlock 15 54 0xc282c25816704ce0d5c3708a91182a69694154cbc9a79451c30e9a6a485099713982cdc6951072a398484a916122ea570593b062e2b8466a901522ce4754b3328d05958d2e2ca582e711a23c54b0b28a05540b2f169e34d86bb165aad35871129ae595cd72⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible2Modes.m382.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨10,
      wordBlock 15 60 0x4d6d05da158440d88db13a22c4460a8ce51ada6354cea9a5a5154b2d269e5968b5d2574cb299a6a455890a132827306950e4e20e54730909522ea5705160acc619445708cd5202a45848e891d443b8c4c1a5c3aa88675198289855c30cc0aa8169e34d86bb13cca8a051c0b4d61844388 ++
      wordBlock 15 3 0x123c8c681950⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible2Modes.m382.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨14,
      wordBlock 15 60 0xb3078e03262e50dca8196172c6e85ad131a3034a1699ad4b7aa73584b1857140e3828635450aaa1850f184638861ccd9a9b533782a2a75e06d29dac1b5896cc6ea2618dcf05ab1364e6d0dda85b5118773ae1a2e775530cee78a618cc519d74bb29a287460ee5a5d74c18b861732d679a ++
      wordBlock 15 8 0x69d34b129985374aca55adab98d853⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible2Modes.m382.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨15,
      wordBlock 15 60 0xa2ed48d299b5611aea35dc6e0a658dcc159c2b44de8c0d285aa735c630c571c1451b184332e6842da85bc0bac17a854852ab8d781b1676b06d98e18dc739a02b64e6d0ada1bb509913354175c2f4aa9c25541ad63604f0cee384628ce089d74bb29a3075046aa8dcb4c18b8617106638c ++
      wordBlock 15 2 0x1a14b4e9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible2Modes.m382.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨17,
      wordBlock 15 60 0xaa815606b2b56b6b107650eca9d983c33794372a0685ad137a50b4cd6a0cd4b7aa73585eb8cd7395142aa85d72c287860d99734216cd4d9b9b5337827a85454e90a5781b167694ed99e39cc8bb9e0b64e6c9dda1bb50a8b9d384ad63604f1c2678aa287460ea08dcb4c4198e3332d679a ++
      wordBlock 15 9 0x386a68d0d1b5d50bc6a794b44ce91a5336⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible2Modes.m382.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨21,
      wordBlock 15 60 0x6852d1b5e715176a4694cdaba8dc14c337982b385681ad137a83354e6b8cd738ccb9a10b66a6d42e3aa90a5571af0362ced2a5ac4b6638e7322ee80ad589b2736856d42644cd505c613d2aa7095506b58d813c70990374616a5c628ce089c713b29a3075046aa8dcb4c18b88331c6665a ++
      wordBlock 15 1 0x30ed⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible2Modes.m382.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨22,
      wordBlock 15 60 0xad6d614ec41d953b82971530cde380c88b950340d689bd285a66b5066a5bd616c315d363aeca8a15542eb96183c710ccb9b35366e6d4cde09c753d42a2a74852c59da53b4a96b12d99e45dcf05a02b5626c9dda1bb509c615173c81b9e2b4616a5c7044e38a8a1d183c18b883332d679a ++
      wordBlock 15 6 0x1a36bca57a5b44ce99b5656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible2Modes.m382.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨24,
      wordBlock 15 59 0xd3a5e755234a6e94e02aa056b6af2371532a06585cb1ba06b42d6898d180c6168a35550c710c399b3536a66f02e3aa90a5781b4a96b06d625b31ba89863722ee80ad589b273686ed4461dce309d70dd54c33b90374616a5c618cc519c1138e275d2eca6e5a5d74c18b8617106665a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible2Modes.m382.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span380 : GammaIrreducible2Modes.m380.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span382 : GammaIrreducible2Modes.m382.Ranked models[2]! GammaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p31) input3 (by decide +kernel) h3))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p31) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p31) input9 (by decide +kernel) h9))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input12 (by decide +kernel) h12)))))


end Seven.GateBits.GammaIrreducible2Rows4
