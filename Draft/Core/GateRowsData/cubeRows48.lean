module

public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix02111
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows48

def input0 : Chunk := ⟨0,
      wordBlock 24 40 0x829d1488ed14a3468aa34caaa831aec1a671c1aa6106354a08e8d408e8dd2ac7b32d0b1d2d5b213506b335e42a4f581c519d6e5a0673629894706a4a746814872add94ec94988a5d9ab231a3444ab8340ab8344ac1a321cc5221cc5321cc816e5a3671705a617601ae94ecaaa86d14b900f3c4368acc815d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m179422.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 45 0xad015db83461ba00f3c1a661c22671c6368acc5314d481ae0558dc08e8dd0a33310a33b110e46a1153b11153b32ac7b32d0b1d3506b335e42a4e0d2e4f581c519d6e51ed6a5a06735a364a629894706a4a746814872add948cae94ec94988a5d9ab231a83d21b8340ac1a321c45694cc5221cc816e705a617601aea86d14b900f3c4368acc815d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m236230.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 26 0xcc815bccc15b06354908e8d21153a42ac79251ed64706a64875ac9a86d126c5b0b6c5b236e0b0b929d54b46c95b46ca5b50ca5d8364ed83656d886562556b126b6b149ed2a4a3d2a90ea5c935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m433028.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 18 0x7621ad94ecad9ab236a86d22b900f6b910f6cc815b06254908c8d208e8d21113a41153a42ab792519d64705a64706a64a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m199019.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 27 0xb910f6cc815bccc15b06354908e8d21153a42ac79251ed64875ac9a83d12c4568925aae126b5414a37b24b478a4b48c26c5b0b6c5b236e0b0b90ed5490ed6c929384b46c95b46ca5d8364e2556b126b6b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m376166.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 40 0xc226b1cce15c2d5b1b2d5b2335a42d35e42d4f581b53578c5a06765a364e706a4c7468957601ad7621ad86bd5194ec9594ecad9ab236a83d22b8344eb900f6b910f6c43691cc5323cc815b06254906354908c8d208e8d21113a41153a42ab7922ac792519d6451ed64705a64872ac9875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m258068.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 23 0x705a64706a64875ac9a83d12a86d12c43689c4568929aae12eb54153478a59e8c2620b0b72c1b2869d54975384a10ca5ab20d9b8644cc08656c5916c3556b14e3d2a98ea5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m218702.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 24 0x6254908c8d21113a451ed64705a64a86d12c4568929aae12eb54159e8c2620a4e72c1b2745891869d54975384a10d23ab20d9b8644cc08695c5916ccc33223556b14e3d2a98ea5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m100604.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 40 0xaf515cd463a4d5e1aad5e3a42d0b2335a42d35e42d4f481b4f581b5a064e5a3676705a4c7468957601ad86bd51948c9594ec959a92369ab236a86d22b8344eb900f6cc5323cc815bccc15b06254906354908c8d208e8d21113a41153a42ab7922ac792519d6451ed64706a64872ac9875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m205580.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 24 0x9ab8c2a86b22ab4b1bc45d54c5acad08e1aa0a31aa11119c29e3a435e3a44f55495355496226897067927467927626b186b8d29ab8d2a11a5ca83ac9b91a64c0cd12c45d64cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m201206.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 28 0x94881b94e89598881b9ab8c2a34b0ba86b22b83ae2c1aca508e1aa0a30f10a31aa11119c35e3a44f55495355496226897067927467927626897626b186b8d2a11a5cb83ac9b91a64c0cd12c45d64cc5d64cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m83108.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 14 0x62067672c7b28698d6c08cad05115c0a20f110c1aa3553a44e354974568998e8d2ab2ac9b86a64c59d64⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m43742.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 24 0x8728d99728999a98d69ab8c2ab4b1bc1acad06317108c1aa10e1aa11119c29e3a44f554953554970679274679276268986b8d2a11a64a83ac9b83ac9b91a5ccc5d64cccd12cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m30620.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 18 0x5a3676706a4c7621ad86bd51875ad994ec959ab236a86d22b8344eb910f6cc5323ccc15b06354908e8d21153a42ac792706a64c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m236927.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 27 0x94ecadb910f6ccc15b06354908e8d21153a451ed64706a64a86d1225aae126b54126b69149ed226c5b236e0b0b90ed6c935a4cb46c95b46ca5b50ca5d8364ed83656d886562556b149ed2a4a3d2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m414074.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 24 0x75a881ba9444cf43020438d20455490863a40868d21055491063a428e79234e7924d5d64515d6471e1aa71ea6475e1aa863ac99a3ac9aab0f1aacd12bab0f1c7515cc75689cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m295976.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 39 0xa32549c0c792c193a42d5b1b2d5b2335a42d35e42d4f581b53578c5a064e5a3676706a4c7468157621ad875ad9948c9594ecad9a92369ab236a83d22b8340eb8344eb900f6b910f6c45691cc5223ccc15b06254906354908c8d208e8d21113a41153a42ac792519d64706a64872ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m256610.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 27 0x438d20455490838d20863a41055491063a428c79228e79234e7924d5d64511d64515d64619a64719a6471e1aa75e1aa862ac9863ac99a3ac9aab0f1aabd12aacd12bab0f1c72689c7515cc75689cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m138512.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 41 0x29eb222ac7b22d5b1b2d5b2335a42d4f481b4f581b519d6c53564c53578c5a06765a364e7468957601ad86bc91872ad9948c9594ecad9a9236b8344eb900f6c43691cc5323cc815bccc15b06254906354908c8d208e8d21113a41153a42ac792519d6451ed64705a64706a64872ac9a83d12a86d12c43689c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m243488.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 25 0x7621ad9ab236b8344eb910f6cc5223cc5323ccc15b06354908e8d21153a4706a64a86d12c45689255ad926b54126b69149ed224a37b24b48c26c5b23935384b46c95d8364e4a3d2a935a5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m357212.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 41 0x9ab0f1a32549b3519cc226b1c636b1c9e0ead4e1aad5e1aad5e3a40558d910e46c10e56c29eb222d5b1b2d5b2335e42d4f581b53564c5a364e5a36767468157468957621ad86bd5194ec9594ecad9ab236b8340eb910f6c45691cc5223ccc15b06354908e8d21153a42ac79251ed64706a64875ac9a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m239114.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 24 0x4d581b75a881962cad9a3236ba9444cf43020455490863a410554928e79234e7924d5d64515d64619a6471ea6475e1aa863ac9a2cd12aacd12bab0f1c32689c7515cc75689cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m121016.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 35 0x2d5b1b35e42d4f481b4f581b5a0676705a4c7468157601ad7621ad86bd51948cad94ec9594ecad9ab236a83d22b8340eb8344eb900f6c43691cc5223cc5323ccc15b06254906354908c8d208e8d21113a41153a42ac792519d6451ed64706a64875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m199748.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 38 0xc63689c636b129eae22d0b232d5b1b35e42d4f581b53578c5a06765a364e7468157601ad7621ad86bd51948c9594ecad9ab236b8340eb900f6b910f6c43691cc5223cc815bccc15b06254906354908c8d208e8d21113a42ab792519d6451ed64705a64706a64872ac9a83d12a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m81650.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 23 0xcc5323706a64872ac9a83d12a86d12c43689c4568929aae12eb54153478a59e8c2620b0b72c1b2869d54975384a10ca5a10d23ab20d9c08695c5916c3556b14e3d2a98ea5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m42284.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 39 0xb3519cc9e0eaccd15cd1e3a4d5e3a42d5b1b2d5b2335a42d4f581b51ed6c53564c5a364e5a3676705a4c706a4c7468957601ad7621ad86bc91872ad994ec9594ecad9a9236a83d22a86d22b8340eb8344eb910f6c43691c4569106254906354908c8d208e8d21113a42ab7922ac792875ac9c43689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m186626.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 43 0xba30f1c63689c636b1c6b6b1ccc792ccd15ccd517129eb222d5b1b2d5b2335a42d4f481b53578c5a06765a364e7468157468957601ad86bd51948cad94ecad9a9236b8344eb900f6b910f6cc5223cc815bccc15b06254906354908c8d208e8d21113a41153a42ab7922ac792519d64706a64872ac9875ac9a83d12a86d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m68528.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 36 0xa950f1b950f1ccc792ccd15c2d5b1b35a42d4f481b5a06765a364e705a4c7468157601ad7621ad94ec9594ecad9a9236a86d22b8344eb900f6b910f6c43691cc815b06254906354908c8d208e8d21113a41153a42ab792519d6451ed64706a64872ac9875ac9a83d12c45689⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m29162.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 21 0x528d90a43b210956c29bb222ed54453678a59b8c1624b0a74089586dd54976382a12ca1b8044ec09656cc02233526b14e4d2a72d171989a5cab619cc5b0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m16040.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 21 0x9a98d69ab816c5acad08e0ea0a31aa11115c11519c29e3a435e3a44f55495355496226b17626b186b8d29ab8d2a11a5cb83ac9b91a64c0cd12c0cd2acccd12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m24788.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m179422,[input0]⟩,⟨cubeModes.m236230,[input1]⟩,⟨cubeModes.m433028,[input2]⟩,⟨cubeModes.m199019,[input3]⟩,⟨cubeModes.m376166,[input4]⟩,⟨cubeModes.m258068,[input5]⟩,⟨cubeModes.m218702,[input6]⟩,⟨cubeModes.m100604,[input7]⟩,⟨cubeModes.m205580,[input8]⟩,⟨cubeModes.m201206,[input9]⟩,⟨cubeModes.m83108,[input10]⟩,⟨cubeModes.m43742,[input11]⟩,⟨cubeModes.m30620,[input12]⟩,⟨cubeModes.m236927,[input13]⟩,⟨cubeModes.m414074,[input14]⟩,⟨cubeModes.m295976,[input15]⟩,⟨cubeModes.m256610,[input16]⟩,⟨cubeModes.m138512,[input17]⟩,⟨cubeModes.m243488,[input18]⟩,⟨cubeModes.m357212,[input19]⟩,⟨cubeModes.m239114,[input20]⟩,⟨cubeModes.m121016,[input21]⟩,⟨cubeModes.m199748,[input22]⟩,⟨cubeModes.m81650,[input23]⟩,⟨cubeModes.m42284,[input24]⟩,⟨cubeModes.m186626,[input25]⟩,⟨cubeModes.m68528,[input26]⟩,⟨cubeModes.m29162,[input27]⟩,⟨cubeModes.m16040,[input28]⟩,⟨cubeModes.m24788,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span179422 : cubeModes.m179422.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span236230 : cubeModes.m236230.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span433028 : cubeModes.m433028.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span199019 : cubeModes.m199019.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span376166 : cubeModes.m376166.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span258068 : cubeModes.m258068.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span218702 : cubeModes.m218702.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span100604 : cubeModes.m100604.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span205580 : cubeModes.m205580.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span201206 : cubeModes.m201206.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span83108 : cubeModes.m83108.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span43742 : cubeModes.m43742.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span30620 : cubeModes.m30620.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span236927 : cubeModes.m236927.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span414074 : cubeModes.m414074.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span295976 : cubeModes.m295976.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span256610 : cubeModes.m256610.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span138512 : cubeModes.m138512.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span243488 : cubeModes.m243488.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span357212 : cubeModes.m357212.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span239114 : cubeModes.m239114.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span121016 : cubeModes.m121016.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span199748 : cubeModes.m199748.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span81650 : cubeModes.m81650.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span42284 : cubeModes.m42284.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span186626 : cubeModes.m186626.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span68528 : cubeModes.m68528.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span29162 : cubeModes.m29162.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span16040 : cubeModes.m16040.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span24788 : cubeModes.m24788.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows48
