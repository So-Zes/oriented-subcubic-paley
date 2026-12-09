module

public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows49

def input0 : Chunk := ⟨0,
      wordBlock 24 29 0x6344e08e8951153232d5ad92d5ae135e56c4f48c24f58d951ed225a378a5a37b2629816706b0a706b22875a4c94ed5494ed6c9a93849ab3b2a86c95a86ca5c1a225c456542ab6b151ed2a762171875a5cb9119cccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m237656.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 17 0x4544c08389108689510532310632228e69534e56c4d58d9515d2371eb2275e16c863a4e9a33b2aabc91bab1b2c7564ccf50d9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m119558.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 23 0x6254908c8d21113a4c436892d5ae14f58c15a37b2629816705b0b705b2394ed549a93849ab382a3440ba86ca5c1a225c436562ab6b151ed2a762171875a5cb9119cccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m80192.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 23 0x706a64a83d12c456892d5ae135a54135e56c4f48c24f58d95a378a629816705b23706b0a94ed549a9384a3440ba86c95c4364e2ab6b151ed2a762171875a5cb9119cccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m67070.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 22 0x6344e08e8951153232d5ad92d5ae135e56c4f58d951ed225a37b2629816706b0a875a4c94ed549ab382a3440ba86ca5c1a225c456542ab6b1762171b9119cccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m62696.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 39 0x558d90a33b210e56c29eb222d5b1b2d5b2335e42d4f481b4f581b51ed6c53578c5a064e5a364e5a36767468957601ad7621ad86bd51948cad94ec959a92369ab236b8344eb900f6cc5323cc815b06254906354908c8d208e8d21113a41153a42ac792519d64706a64872ac9875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m256124.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 42 0x29eb222d0b232d5b1b35a42d35e42d4f481b4f581b519d6c53578c5a06765a364e5a3676706a4c7468157468957621ad86bc9186bd51948c95948cad9a9236a86d22b8344eb910f6c45691cc5323cc815bccc15b06254906354908c8d208e8d21113a41153a42ab7922ac79251ed64705a64872ac9875ac9a83d12c43689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m199262.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 37 0xc226b1ccc71229eb222d5b1b2d5b2335e42d4f481b53578c5a064e5a06767468957601ad7621ad86bc91872ad9948cad94ecad9ab236a86d22b8344eb900f6b910f6c43691cc5323cc815bccc15b06254906354908c8d21113a41153a42ab792519d6451ed64705a64875ac9a83d12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m81164.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 23 0x8e8d21153a4519d64c4368929aae12eb54153478a59e8c2620a4e620b0b72c1b2745891869d54975384a10ca5a10d23ab20d9c08656c5916ccc33223556b14e3d2a98ea5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m41798.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 35 0xc0c712ccc7122d5b1b35a42d4f481b5a364e5a3676706a4c7468157601ad7621ad94ecad9a9236a86d22b8344eb900f6b910f6c43691cc5323cc815b06254906354908c8d208e8d21113a41153a42ab7922ac792519d6451ed64706a64872ac9875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m28676.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 41 0xaf5549b9105cc636b1ccc712ccc792cd5171d1e1aad46792d4e7920558d90a33320a33b210e56c29eb222d5b2335e42d4f581b53578c5a364e5a36767468957621ad86bc9186bd5194ec9594ecad9ab236b8344eb910f6cc5223cc5323ccc15b06354908e8d21153a42ac79251ed64706a64875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m237170.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 22 0x75a881960236962cad9a3236ba9444c34302c750d9cf43020455490863a40868d210554928e79234e7924d5d64619a6471ea6475e1aa863ac9aacd12c32689cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m119072.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 37 0xc0c792ccc7920558990a33320a33b210e56c29eb222d0b232d5b1b35a42d35e42d4f581b53564c53578c5a064e5a36767468957601ad7621ad86bc91948cad94ec959ab236b8344eb900f6cc5323cc815b06254908c8d208e8d21113a42ac792519d64706a64875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m79706.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 44 0xaa3d2ac0c12accc792cd51712ac7b22d0b232d5b1b35e42d4f481b51ed6c53578c5a064e5a3676706a4c7601ad86bc9186bd51872ad9948c9594ecad9a9236b8340eb8344eb900f6b910f6c45691cc5323cc815bccc15b06254906354908c8d208e8d21113a41153a42ac792519d6451ed64705a64872ac9875ac9a83d12a86d12c43689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m66584.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 22 0xb90036b91036cc802dccc01b06348908e9121152642ac6d22d5b5c519da45a36c95a36f162c912705b49706b64875b5c94ed9294edaaa32489a83d92c19264c456c9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m79220.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 25 0xcc815bccc15b2ac79251ed64875ac9a83d12255ae125aae126b5416c5b0b6c5b236e0b0b929d54935384935a4cb46c95b46ca5b50ca5d8364ed836562556b149ed2a4a3d2a90ea5c935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m374060.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 37 0xa33b210e56c2ac7b22d5b2335e42d4f581b51ed6c53578c5a06765a364e705a4c706a4c7468957601ad86bd51872ad994ec9594ecad9a92369ab236a86d22b8344eb900f6c43691cc5323cc815b06254906354908c8d208e8d21113a41153a42ab792519d6451ed64875ac9c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m199100.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 24 0x2ac792519d64706a64872ac9a83d12c4568929aae12eb54153478a59e8c2620a4e72c1b2745891869d54975384a10d23ab20d9b8644cc08695c5916ccc33223556b14e3d2a98ea5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m41636.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 24 0x94ecadb910f6ccc15b06354908e8d21153a451ed64a86d12c45689255ad925aae126b54149ed226c5b236e0b0b90ed6c935a4cb46c95b46ca5d8364ed8865626b6b14a3d2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m355106.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 38 0xa8ed2ac193a4c226b1ccc792cd5171d1e1aad467920558990558d910e46c29eae22d5b1b2d5b2335e42d4f581b53578c5a364e5a3676706a4c7621ad86bc9194ec9594ecad9ab236a86d22b8344eb910f6c45691ccc15b06354908e8d21153a42ac79251ed64706a64875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m237008.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 41 0x35a42d35e42d4f481b4f581b51ed6c53578c5a064e5a06765a364e5a3676705a4c7468157468957621ad86bd51872ad9948c95948cad94ec959a92369ab236a83d22a86d22b8340eb8344eb900f6c43691cc5323cc815b06254906354908c8d21113a41153a42ab7922ac79251ed64705a64875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m197642.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 39 0x558990a333210e46c2d5b1b2d5b2335e42d4f481b519d6c53564c53578c5a364e5a3676705a4c7468957601ad86bc91872ad994ec9594ecad9ab236a86d22b8344eb900f6b910f6cc5323cc815b06254906354908c8d208e8d21113a41153a42ac79251ed64705a64872ac9a83d12a86d12c43689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m79544.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 40 0x29eb222d5b2335a42d35e42d4f481b4f581b519d6c51ed6c53578c5a06765a364e5a3676705a4c7468957601ad86bc91872ad9875ad9948c9594ecad9a9236a83d22b8340eb900f6b910f6c43691cc5323cc815b06254906354908c8d208e8d21113a41153a42ab7922ac792519d64872ac9c43689c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m184520.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 36 0xc1a6b1c5a68929eb222d0b1b2d5b1b35a42d4f581b53564c5a06765a3676705a4c7468957601ad7621ad86bc91875ad994ecad9a9236b8344eb900f6b910f6cc5323cc815bccc15b06254908c8d21113a42ab792519d6451ed64706a64872ac9875ac9a83d12c43689c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m22682.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 25 0x706a64a86d12c456892ab6912d5ae135e56c4f58c151ed225a378a629816706b0a875a4c94ed5494ed6c9ab382a3440ba86c95c1a225c456542ab6b151ed2a762171875a5cb9119cccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m60590.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 41 0xb3519cb830eab9105cc5a171cc5171ccc12ad1e1aad4e19c0558d90a33b210e56c2ac7b22d0b1b2d0b2335e42d4f481b4f581b5a064e706a4c7468957621ad86bd51948c95948cad9a9236a83d22b8344eb900f6cc5323cc815bccc15b06254908c8d21113a41153a42ac792519d64706a64875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m197156.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 23 0xb910f6cc5323cc815bccc15b0635491113a42ac792706a64875ac925aae14a37b26c5b0b90ed6c929384b46c95b46ca5b50ca5d8364ed836562556b126b6b149ed2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m374006.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 37 0x2d5b2335e42d4f581b51ed6c5a06765a364e5a3676705a4c706a4c7468957601ad7621ad872ad9875ad994ec9594ecad9ab236a83d22b8344eb900f6c43691c45691cc5323cc815b06254906354908c8d208e8d21113a41153a42ab792519d64705a64872ac9a83d12c43689c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m199046.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 24 0x6254908c8d21113a4705a64706a64a86d12c43689c456892eb54159e8c2620b0b72c1b2745891869d54975384a10d23ab20d9b8644cc08695c5916ccc33223556b14e3d2a98ea5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m41582.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 25 0x94ecadb8344eb910f6cc5323ccc15b06354908e8d21153a42ac79251ed64706a64c45689255ad926b54149ed224b48c26c5b236e0b0b935384b46c95d8364ed8865626b6b14a3d2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m355052.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m237656,[input0]⟩,⟨cubeModes.m119558,[input1]⟩,⟨cubeModes.m80192,[input2]⟩,⟨cubeModes.m67070,[input3]⟩,⟨cubeModes.m62696,[input4]⟩,⟨cubeModes.m256124,[input5]⟩,⟨cubeModes.m199262,[input6]⟩,⟨cubeModes.m81164,[input7]⟩,⟨cubeModes.m41798,[input8]⟩,⟨cubeModes.m28676,[input9]⟩,⟨cubeModes.m237170,[input10]⟩,⟨cubeModes.m119072,[input11]⟩,⟨cubeModes.m79706,[input12]⟩,⟨cubeModes.m66584,[input13]⟩,⟨cubeModes.m79220,[input14]⟩,⟨cubeModes.m374060,[input15]⟩,⟨cubeModes.m199100,[input16]⟩,⟨cubeModes.m41636,[input17]⟩,⟨cubeModes.m355106,[input18]⟩,⟨cubeModes.m237008,[input19]⟩,⟨cubeModes.m197642,[input20]⟩,⟨cubeModes.m79544,[input21]⟩,⟨cubeModes.m184520,[input22]⟩,⟨cubeModes.m22682,[input23]⟩,⟨cubeModes.m60590,[input24]⟩,⟨cubeModes.m197156,[input25]⟩,⟨cubeModes.m374006,[input26]⟩,⟨cubeModes.m199046,[input27]⟩,⟨cubeModes.m41582,[input28]⟩,⟨cubeModes.m355052,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span237656 : cubeModes.m237656.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span119558 : cubeModes.m119558.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span80192 : cubeModes.m80192.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span67070 : cubeModes.m67070.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span62696 : cubeModes.m62696.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span256124 : cubeModes.m256124.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span199262 : cubeModes.m199262.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span81164 : cubeModes.m81164.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span41798 : cubeModes.m41798.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span28676 : cubeModes.m28676.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span237170 : cubeModes.m237170.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span119072 : cubeModes.m119072.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span79706 : cubeModes.m79706.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span66584 : cubeModes.m66584.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span79220 : cubeModes.m79220.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span374060 : cubeModes.m374060.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span199100 : cubeModes.m199100.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span41636 : cubeModes.m41636.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span355106 : cubeModes.m355106.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span237008 : cubeModes.m237008.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span197642 : cubeModes.m197642.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span79544 : cubeModes.m79544.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span184520 : cubeModes.m184520.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span22682 : cubeModes.m22682.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span60590 : cubeModes.m60590.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span197156 : cubeModes.m197156.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span374006 : cubeModes.m374006.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span199046 : cubeModes.m199046.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span41582 : cubeModes.m41582.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span355052 : cubeModes.m355052.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows49
