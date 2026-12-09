module

public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows50

def input0 : Chunk := ⟨0,
      wordBlock 24 41 0xba30f1c226b1c9e0eaccc32acd515cd0e792d4e1aad5e3a40558d90a33b210e56c29eb222d5b1b2d5b2335e42d4f581b51ed6c5a364e5a3676706a4c7468957621ad86bd51875ad994ec9594ecad9ab236a86d22b8344eb910f6c45691cc5323ccc15b06354908e8d21153a42ac79251ed64706a64875ac9c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m236954.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 39 0x2d5b1b2d5b2335a42d35e42d4f481b4f581b51ed6c53578c5a06765a364e705a4c706a4c7468957601ad7621ad86bc91872ad9875ad9948cad94ec959a9236a83d22b8344eb900f6b910f6c43691c45691cc5323cc815b06254906354908e8d21113a41153a42ab792706a64872ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m197588.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 38 0x558990a333210e46c2ac7b22d5b1b2d5b2335e42d4f481b51ed6c5a06765a364e5a3676705a4c706a4c7468157621ad872ad9948cad94ec9594ecad9ab236a83d22b8340eb900f6c43691cc5223cc815b06254908c8d208e8d21153a42ab792519d64705a64706a64875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m79490.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 39 0x29eb222d0b1b2d5b2335a42d35e42d4f581b53564c5a06765a364e705a4c7468957601ad86bd51872ad9948c95948cad94ecad9a9236a86d22b8344eb900f6c43691cc5323cc815b06254906354908c8d208e8d21113a41153a42ab792519d6451ed64705a64706a64875ac9a86d12c43689c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m184466.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 37 0x558d90a33b210e56c2d5b1b35e42d4f581b53578c5a06765a364e705a4c7468157468957601ad86bd51875ad994ec9594ecad9ab236a86d22b8344eb900f6b910f6cc5323cc815b06354908c8d208e8d21113a41153a42ac792519d6451ed64705a64706a64872ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m22628.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 26 0x2d5ad92d5ae135a5414f48c251ed225a378a5a37b2629816705b23875a4c94ed5494ed6c9a93849ab3b2a3440ba86c95a86ca5c1a225c4364ec456542ab6b151ed2a762171875a5cb9119cccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m60536.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 39 0xb91464c45749d1e1aa0558992ac7b22d0b232d5b2335e42d4f481b4f581b51ed6c5a064e5a0676705a4c7468957601ad86bd51872ad9875ad9948c9594ec9594ecad9a9236a83d22b8344ec45691cc5323cc815bccc15b06354908c8d21113a41153a42ab792519d64706a64875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m197102.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 26 0xcc815bccc15b06354908e8d21153a42ac79251ed64706a64875ac9a86d126c5b0b6c5b236e0b0b929d54b46c95b46ca5b50ca5d8364ed83656d886562556b126b6b149ed2a4a3d2a90ea5c935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m413354.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 27 0xb910f6cc815bccc15b06354908e8d21153a42ac79251ed64875ac9a83d12c4568925aae126b5414a37b24b478a4b48c26c5b0b6c5b236e0b0b90ed5490ed6c929384b46c95b46ca5d8364e2556b126b6b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m356492.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 40 0xc9e3a4d1e1aad5e3a42d5b1b2d5b2335a42d35e42d4f581b53578c5a06765a364e706a4c7468957601ad86bd5194ec9594ecad9ab236a83d22b8344eb900f6b910f6cc5323cc815bccc15b06254906354908c8d21113a41153a42ab7922ac792519d6451ed64705a64706a64872ac9875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m238394.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 36 0x2d0b2335e42d5a064e5a06765a364e706a4c7468957601ad7621ad875ad9948c95948cad94ec959ab236a83d22a86d22b8344eb900f6b910f6c43691c45691cc5323cc815bccc15b06254906354908c8d21113a42ab7922ac79251ed64705a64706a64872ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m199028.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 36 0x2d5b1b4f481b5a06767468957601ad7621ad86bd51948c9594ec9594ecad9a92369ab236a83d22a86d22b8344eb900f6b910f6c43691cc5323cc815bccc15b06254906354908c8d208e8d21113a41153a42ab7922ac792519d6451ed64705a64706a64875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m80930.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 40 0x82cd12b15171c8e19cccd15cd4e7922d0b2335a42d35e42d4f481b4f581b5a064e5a3676705a4c7468957601ad7621ad948c95948cad94ec959a92369ab236a86d22b8344eb900f6c43691cc5323ccc15b06254906354908c8d208e8d21113a42ab7922ac792519d6451ed64706a64872ac9875ac9c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m185906.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 27 0x9a98d69ab8c19ab8c2a86b22ab4b1bc43d510a30f10a31aa11119c11519c29e3a435e3a44f55495355496226897467927626897626b186b8d2a11a5ca11a64a83ac9b91a64c0cd12cc5d64cccd12cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m24068.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 39 0xba30f1cd5171d4e7922d5b1b2d5b2335a42d35e42d4f481b4f581b5a064e5a36767468157601ad7621ad86bd51875ad9948c9594ecad9a92369ab236a83d22b8340eb900f6c45691cc5223cc815bccc15b06254906354908c8d208e8d21113a41153a42ac792519d64706a64872ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m236936.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 25 0x75e1ad9a3236ba9444bab0f6cf4302cf515b0438d20838d20868d21055491063a428c79234e792511d64619a6475e1aa862ac9863ac99a3ac9a2cd12aabd12aacd12c32689c75689cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m118838.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 37 0xc636b1cc815c29eae22d0b232d5b1b35e42d4f581b53578c5a06765a364e7468157601ad7621ad86bd51948c9594ecad9ab236b8340eb900f6b910f6c43691cc5223ccc15b06254906354908c8d208e8d21113a42ab792519d6451ed64705a64706a64872ac9a83d12a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m61976.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 39 0x558d90a33b210e56c29eb222d5b1b2d5b2335e42d4f481b4f581b51ed6c53578c5a064e5a364e5a36767468957601ad7621ad86bd51948cad94ec959a92369ab236b8344eb900f6cc5323cc815b06254906354908c8d208e8d21113a41153a42ac792519d64706a64872ac9875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m236450.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 25 0xcc815bccc15b2ac79251ed64875ac9a83d12255ae125aae126b5416c5b0b6c5b236e0b0b929d54935384935a4cb46c95b46ca5b50ca5d8364ed836562556b149ed2a4a3d2a90ea5c935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m354386.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 23 0xb910f6cc5323cc815bccc15b0635491113a42ac792706a64875ac925aae14a37b26c5b0b90ed6c929384b46c95b46ca5b50ca5d8364ed836562556b126b6b149ed2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m354332.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 27 0x94ecadb910f6ccc15b06354908e8d21153a451ed64706a64a86d1225aae126b54126b69149ed226c5b236e0b0b90ed6c935a4cb46c95b46ca5b50ca5d8364ed83656d886562556b149ed2a4a3d2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m413348.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 25 0x7621ad9ab236b8344eb910f6cc5223cc5323ccc15b06354908e8d21153a4706a64a86d12c45689255ad926b54126b69149ed224a37b24b48c26c5b23935384b46c95d8364e4a3d2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m356486.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 41 0x94e1aaaf5549b35549ba30f1c5515cc9e0eac9e3a4d1e3a4d4e792d5e3a40558d90a33b210e46c29eb222d5b1b2d5b2335e42d4f581b53564c5a364e5a3676706a4c7468157468957621ad86bc91875ad994ec9594ecad9ab236a86d22b910f6ccc15b06354908e8d21153a42ac79251ed64706a64875ac9c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m238388.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 35 0x2d5b1b35e42d4f481b4f581b5a0676705a4c7468157601ad7621ad86bd51948cad94ec9594ecad9ab236a83d22b8340eb8344eb900f6c43691cc5223cc5323ccc15b06254906354908c8d208e8d21113a41153a42ac792519d6451ed64706a64875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m199022.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 38 0xc63689c636b129eae22d0b232d5b1b35e42d4f581b53578c5a06765a364e7468157601ad7621ad86bd51948c9594ecad9ab236b8340eb900f6b910f6c43691cc5223cc815bccc15b06254906354908c8d208e8d21113a42ab792519d6451ed64705a64706a64872ac9a83d12a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m80924.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 39 0xb35549c9e3a4d5e3a42d5b1b2d5b2335a42d4f581b51ed6c5a364e5a3676705a4c7468157468957601ad7621ad872ad994ec9594ecad9ab236a86d22b8340eb900f6c45691cc815b06254906354908c8d208e8d21113a41153a42ab7922ac792519d6451ed64706a64872ac9875ac9a83d12c43689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m185900.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 26 0x9a98d69ab8c19ab8c2a86b22cc5d630a30ea11119c11515c11517129e3a435e3a44f55495355496226897067927467927626b186b8d2a11a5ca11a64b83ac9b91a64c0cd2acc5d64cccd12cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m24062.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 42 0x9abd12af5549b35549c193a4c22689c453a4c9e3a4cd515ccd5171d1e1aad4e19c0558990a33320a33b210e46c10e56c29eb222d5b2335e42d4f581b53578c5a364e7468157621ad86bc9186bd5194ec9594ecad9ab236b8340eb910f6cc5223ccc15b06354908e8d21153a42ac79251ed64706a64875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m236930.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 26 0x71e16c75a88175e1ad862cad960236962cad9a3a4e9a3aceaac1b2ba9444bab0f6c750d9c7515bcf4302cf515b0455490868d21063a428e7924d5d6471ea64863ac9aacd12c32689c75689cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m118832.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 38 0xc0c652c19a64c226b1c63689ccc1aacd515ccd51710558990a333210e46c29eae22ac7b22d5b1b35e42d4f581b53578c5a364e706a4c7468157468957621ad86bd51875ad994ecad9ab236b8340eb910f6cc5223ccc15b06354908e8d21153a42ac79251ed64706a64875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m61970.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m236954,[input0]⟩,⟨cubeModes.m197588,[input1]⟩,⟨cubeModes.m79490,[input2]⟩,⟨cubeModes.m184466,[input3]⟩,⟨cubeModes.m22628,[input4]⟩,⟨cubeModes.m60536,[input5]⟩,⟨cubeModes.m197102,[input6]⟩,⟨cubeModes.m413354,[input7]⟩,⟨cubeModes.m356492,[input8]⟩,⟨cubeModes.m238394,[input9]⟩,⟨cubeModes.m199028,[input10]⟩,⟨cubeModes.m80930,[input11]⟩,⟨cubeModes.m185906,[input12]⟩,⟨cubeModes.m24068,[input13]⟩,⟨cubeModes.m236936,[input14]⟩,⟨cubeModes.m118838,[input15]⟩,⟨cubeModes.m61976,[input16]⟩,⟨cubeModes.m236450,[input17]⟩,⟨cubeModes.m354386,[input18]⟩,⟨cubeModes.m354332,[input19]⟩,⟨cubeModes.m413348,[input20]⟩,⟨cubeModes.m356486,[input21]⟩,⟨cubeModes.m238388,[input22]⟩,⟨cubeModes.m199022,[input23]⟩,⟨cubeModes.m80924,[input24]⟩,⟨cubeModes.m185900,[input25]⟩,⟨cubeModes.m24062,[input26]⟩,⟨cubeModes.m236930,[input27]⟩,⟨cubeModes.m118832,[input28]⟩,⟨cubeModes.m61970,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span236954 : cubeModes.m236954.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span197588 : cubeModes.m197588.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span79490 : cubeModes.m79490.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span184466 : cubeModes.m184466.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span22628 : cubeModes.m22628.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span60536 : cubeModes.m60536.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span197102 : cubeModes.m197102.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span413354 : cubeModes.m413354.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span356492 : cubeModes.m356492.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span238394 : cubeModes.m238394.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span199028 : cubeModes.m199028.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span80930 : cubeModes.m80930.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span185906 : cubeModes.m185906.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span24068 : cubeModes.m24068.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span236936 : cubeModes.m236936.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span118838 : cubeModes.m118838.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span61976 : cubeModes.m61976.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span236450 : cubeModes.m236450.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span354386 : cubeModes.m354386.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span354332 : cubeModes.m354332.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span413348 : cubeModes.m413348.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span356486 : cubeModes.m356486.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span238388 : cubeModes.m238388.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span199022 : cubeModes.m199022.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span80924 : cubeModes.m80924.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span185900 : cubeModes.m185900.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span24062 : cubeModes.m24062.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span236930 : cubeModes.m236930.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span118832 : cubeModes.m118832.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span61970 : cubeModes.m61970.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows50
