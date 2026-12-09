module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix01112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows21

def input0 : Chunk := ⟨0,
      wordBlock 24 32 0x35e3a54f554b53544459944459946e5a046e6226b162965670665472965674678d76078d76278d87588197288197289d9888d69a98d6a11a66a34b0ba83ae6a83b0ab83ae6b90ae6b91a5cc0cd2ac1aca5c45ca1c5aca1c5aca5cc5d53cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m188094.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 32 0x2d53333503a535e3a553544459944459946e5a046e5a346e70665472965472965674678d7626b186b88194889d94e89d97289d9a98d6a83b0aab4b0aab4b0bb83ae6b90ae6b91a5cb91ae6c43ca1c45ca1c5aca1c5aca5cc5d53cc8d53cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m69996.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 31 0x4f554b53554b5a346e6226b162965462965670565470665472965472965674678d76078d76278d87289d94889d94e89d9888d69ab8d6a11a5ca34b0ba83b0aa86b0ac0cd2ac1aca1c1aca5c43ca1c45ca1c5aca5cc5d53cc8d53cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m30630.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 18 0x9888d6b91a5cc09656c5b0eecccd2a29b3022ed3333523a54e454b53644459b46e72d65474078d86d88197689d9898d6ab6b0acc0d53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m17508.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 49 0xb880eeb910ddb91d66c19444c19a66c45793c620f1c636b1cc8793ccc1aacd0333cd515ccec173cec30206356e08e8dd1153b329eae52ac7b32d0b252ec4023507b335a4014e0d6e4f48024f5801519d6e53578b622b0d6298967468147601b386bc96872add948cae972201988add9a92049ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m68538.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 54 0xa86d13a9e0eab83ca1b83d61b90ca5b90d26b9946eba00eeba30eebb044dc2c670c4368dc636b1c6b171cc5654cc819dcc8693ccc1a8cd0173cd5171cd8326cdc302ce0173cec33305589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d5a364a622a4d62989462c893706a4a729170746894872ad8948c9394ec94988a5da11d26a3244da3444aa83d26ab40d8c19326c45693⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m68538.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 35 0x2ec3022ec33351e44453554b59944459946e5a046e6226b162965670678d72965474678d76068d76078d76268d86b88186b8d687289d94889d94e89d9728819888d6a11a5ca11a66a34b0ba83ae6a83b0aa86b0ab90a66c0cd2ac1aca5c43ca1c45d53cc8d13cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m11676.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 18 0x990ae6aa3d2aba30eec636b1c6b6b1cd0173cd5333ce0173cec173cec30210554b1063a5719a6675a881aacd13ba9444c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m118353.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 38 0x715a5c735a5c74819d75019d77219d855ca19503a595aca595e3a595eca5983ae6990ae6991a5c999ae6a1aca5a8e19daa3d2aba00eeba30eec29656c2c333c55173c556b1cd0333ce0173ce03330438d604554b0863a510554b619a6661a88175a881a29444a2cd13c34302c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m295500.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 38 0x70ea5c74819d74e19d75019d9503a595aca5990ae6991a5c991ae6999ae6a1aca5aa3d2ab880eeba00eeba30eec55173c556b1c636b1cd0173cd0333cd5173ce0173cec1730438d604554b0838d60863a51063a561a881719a6675a881a29444a2cd13aacd13ba9444c3268dc34302cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m138036.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 44 0xb9946eba30f1ba346ecc5753ccc16ecdc202cec302d0e654d1e3a5d5e1aa06356e08e8dd1153b329eae529eb252ac7b32d0b252ec4023507b335e4044e0d6e4f580153564b53578b5998045a0673622b0d6298967468147601b386bc96948cae972201988add9ab202a11ca6a3444bb8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m243012.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 46 0x999ae6b3554bba00eec9e384cd5171cd5173ce0173d0e19dd1e3a5d4678dd4e79405589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d62989462c893706a4a7291707291b07468947621b0872ad8948c93988a5da11d26a3444aa83d21a83d26ab4198b8344ac0c693c19326c45694c5a0e8cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m243012.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 38 0x70ea5c715a5c74819d74e89d75019d845d53855ca19503a595e3a5990ae6991a5c991ae6999ae6a8e19da8ed2aa9ed2aaa3d2ab880eeb99444ba00eeba346ec29656c556b1c630eecd0333cd5173ce0173cec173cec3020838d610554b1063a5719a6675a881aacd13ba9444c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m124914.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 45 0xaf5544cd5333ce0333cec333d0e654d1e382d4678dd48793d4e19dd4e1aa06356e08e8dd1153b329eb252ac7b32d0b252ec4023507b335e42a4e0d6e4f5801519d6e53564b5998045a0673622b0d629896705a4b7468147601b386bc96872add948cae972201988add9ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m238638.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 47 0x97228197278d999ae6b90c66b990eeba30eec9e384c9e3a5cd0173cec333d05794d1e3a5d4678d05589c06256808c8d80a333110e46a1113b02d0b262d5b213506b34e0d2e519d685a064d622a4d62989462c893706a657291b07468947621b0872ad8948c9394ec94988a5da11d26a3244da83d21ab40d8ab4198b8344ac0c693c19326c45693c5a168ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m238638.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 40 0x4ecd5370ea5c715a5c735a5c74819d74e19d75089d77219d855ca195aca595e3a5990ae6991a5c991ae6999a66999ae6a8ed2aa9ed2aaa3d2ab880eeb8846eb990eeb99444ba00eeba30eec556b1c636b1c6b6b1cd5173ce0173cec1730838d610554b1063a5719a6675a881aacd13ba9444c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m120540.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 52 0xab450bab458bb83ce6b99444ba30f1bb540bc1946ec5a8c1c620f1c630f1c6b6b1cc5754cd515ccd5173cd5333cde302cec173cec302cec33306356e08e8dd1153b329eb252ac7b32d0b252ec4023507b335a4014f48024f581c519d6e5998045a0673622b0d629896705a4b7468147601b386bc96872add948cae972201988add9a92049ab202a11ca6b8340ab900ddc0c653c1a325c43696cc5221⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m81174.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 51 0x9b4acaab450bb880eeb90ce6b9946eba30eeba346ec226b1c48693c6b6b1cc8753ccc12acd5173cde302ce0173cec173cec33005589c0625680a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d62989462c893706a657468947621b0872ad8948c9394ec94988a5da11d26a3244da83d21a83d26ab4198b8344ab910f0c0c693c19326c45693cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m81174.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 48 0xaf454bb83ce6b910ddb91226b91ce6c9e382cc5b0bccc16ecdc302d05654d0e1aad4819dd48793d5a3a5d5e1aa06356e08e8dd1153b329eb252ac7b32d0b252ec4023507b335e4044e0d6e4f580153564b5998045a0673622b0d629896705a4b7468147601b386bc9686bd56948cae972201988add9ab202a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m186150.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 49 0xb90c66bb044dc9e0eacc554bcc8716d05794d0678dd0e794d191a8d5e384d5e3a505589c06256808c8d80a333110e46a2ac7b02d0b263506b34e0d2e519d685a064d5a364a622a4d62989462c893706a4a706a657291707468947621b0872ad8948c9394ec94988a5da11d26a3244da83d21a83d26ab4198b8344ab910f0c0c693c19326c1a321c45694c5a0e8cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m186150.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 44 0xab450bbb340ac43756c630f1c6316eccc12acd515ccd5333cd8226cec173cec30206356e08e8dd1153b329eb252ac7b32d0b252ec4023507b335a40135e4044e0d6e4f5801519d6e53564b5998045a0673622b0d629896705a4b7468147601b386bc96872add948cae972201988add9ab202a11ca6a3444ba86d25b900ddc0c653cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m68052.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 49 0x9abc569b3acaab450bb90ce6ba046eba30eec626b1c636b1cc812ecc8753cd0173cd5173ce033305589c0625680a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a364a622a4d62989462c893706a4a706a657291b07468947621b0872ad8948c9394ec94988a5da11d26a3244da83d21a83d26ab40d8ab4198b910f0c0c693c19326c45693c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m68052.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 48 0xb83ce1b83ce6bb440bcc5753cc5754cc5b0bccc12acda225cde30206356e08e8dd1153b329eb252ac7b32d0b252ec4023507b335a40135e4044e0d6e4f48024f581c519d6e53564b5998045a0673622b0d629896705a4b7468147601b386bc96872add948cae972201988add9a92049ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m28686.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 51 0xa9519ca9619db91ce6bb5444c438d6c452a1c48693c4b0eec4e0eacc5b0bccc568ccc753cdc302cde30205589c0625680a333110e46a1113b02d0b262d5b213506b34e0d2e519d685a364a622a4d62989462c893706a4a706a657468947621b0872ad8948c9394ec94988a5da11d26a3244da3444aa83d26ab40d8ab4198b910f0c0c693c19326c1a321c45693c45694c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m28686.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 44 0x29bd2a536a5c62433372d854740ca586d2b186d6b1a1289dab650aab678db80656b808d6b80ce6c0946ec5b2a1c5bae6cc054bcc0753cc0b0b04a89d0943331163a512146e12554b604b0a701a66a84d13bb1444c4268dcdc30205289d0a433310946e29bae63526b14e4d2a53678d72d17386dd53989a5ca12ca1ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m15564.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 30 0x2ec33335a3a535e3a54f454b51e44453544459946e70665472965674678d76078d76268d7626b176278d87588197289d9888d69a98d6a83b0aa86b0ab83ae6b90ae6b91a5cb91a66c45ca1c5aca5cc5d13cc8d13cccd2acccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m11190.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 41 0x4c8d5350678d70e19d74819d75019d75089d95a3a595eca5990a66990ae6991a66a0cd2aa1946ea8e19da8ed2aa9ed2aaa30eeaa3d2ab8846eb990eeba00eec226b1c29654c2c333c55173c556b1c636b1ce0333cec1730438d60863a510554b619a6661a88175a881a29444a2cd13ba9444c3268dc34302cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m119082.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 50 0xba30f1bb3401c43756c452e1c636b1cc8713ccc1aaccc713ccc793cd5173cec17306356e08e8dd1153b329eae529eb252ac7b32d0b252ec4023507b335a40135e42a4e0d6e4f5801519d6e53564b53578b5998045a0673622b0d629896705a4b7468147601b386bd56872add948cae972201988add9ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m66594.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 53 0xab454bb83d61ba30eeba346ec2c333c43361c45794c4d693c5a3a5c63171c6b171cc5361cc5654cc8716cd5173cd5333ce0333cec33305589c08c8d80a333110e46a2ac7b02d0b263506b34e0d2e519d685a064d622a4d62989462c893706a4a706a657291b07468947621b0872ad8948c93988a5da11d26a3244da3444aa83d21ab40d8b8344ab910f0c0c693c19326c1a321c45693c45694c5a168ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m66594.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 29 0x9a3ceeaac133babc56c11266c7209dcf474bcf570b06248d0838d608c91310554b1063a51112662ab6d635a4814f490251eda562c902705b4b719a6675a881875b4b9a9244a32481a86da5ba9444c19244c436d6cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m118596.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m188094,[input0]⟩,⟨cubeModes.m69996,[input1]⟩,⟨cubeModes.m30630,[input2]⟩,⟨cubeModes.m17508,[input3]⟩,⟨cubeModes.m68538,[input4]⟩,⟨cubeModes.m68538,[input5]⟩,⟨cubeModes.m11676,[input6]⟩,⟨cubeModes.m118353,[input7]⟩,⟨cubeModes.m295500,[input8]⟩,⟨cubeModes.m138036,[input9]⟩,⟨cubeModes.m243012,[input10]⟩,⟨cubeModes.m243012,[input11]⟩,⟨cubeModes.m124914,[input12]⟩,⟨cubeModes.m238638,[input13]⟩,⟨cubeModes.m238638,[input14]⟩,⟨cubeModes.m120540,[input15]⟩,⟨cubeModes.m81174,[input16]⟩,⟨cubeModes.m81174,[input17]⟩,⟨cubeModes.m186150,[input18]⟩,⟨cubeModes.m186150,[input19]⟩,⟨cubeModes.m68052,[input20]⟩,⟨cubeModes.m68052,[input21]⟩,⟨cubeModes.m28686,[input22]⟩,⟨cubeModes.m28686,[input23]⟩,⟨cubeModes.m15564,[input24]⟩,⟨cubeModes.m11190,[input25]⟩,⟨cubeModes.m119082,[input26]⟩,⟨cubeModes.m66594,[input27]⟩,⟨cubeModes.m66594,[input28]⟩,⟨cubeModes.m118596,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span188094 : cubeModes.m188094.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span69996 : cubeModes.m69996.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span30630 : cubeModes.m30630.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span17508 : cubeModes.m17508.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span68538 : cubeModes.m68538.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span11676 : cubeModes.m11676.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span118353 : cubeModes.m118353.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span295500 : cubeModes.m295500.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span138036 : cubeModes.m138036.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span243012 : cubeModes.m243012.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span124914 : cubeModes.m124914.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span238638 : cubeModes.m238638.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span120540 : cubeModes.m120540.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span81174 : cubeModes.m81174.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span186150 : cubeModes.m186150.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span68052 : cubeModes.m68052.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span28686 : cubeModes.m28686.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span15564 : cubeModes.m15564.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span11190 : cubeModes.m11190.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span119082 : cubeModes.m119082.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span66594 : cubeModes.m66594.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span118596 : cubeModes.m118596.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows21
