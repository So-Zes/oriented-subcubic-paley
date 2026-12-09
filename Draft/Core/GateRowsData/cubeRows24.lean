module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows24

def input0 : Chunk := ⟨0,
      wordBlock 24 40 0x43289d47588166b8816a3b0a6ab8d6783ae680cd2a834b0b88ed2a8acd138b43028b4b0a8ccd2a8ecd538f5b0ba55ca1a7554bac5d53ad5173af454bb15173b3554bc9e302c9e3a5d05654d1e3a5d4678dd5a3a52556b149ed2a4a3d2a6c5b0b6e01736e0b0b90ea5cb5019db50ca5b7219dd88656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m356520.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 45 0xcc881dd0e654d1e1aad1e382d1e3a506356e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b252ec4023507b335a40135e4024e0d6e4f58014f581c519d66519d6e5998045a0673622b0d629896705a4b7468147601b386bd56872add948c96948cae972201988add9ab201a11ca6a3444bb8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m238422.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 48 0x9abad6ad5173b880eeba046eba346ac6b6b1ce0333cec302d1e384d1e3a5d4e19d05589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4a706a4d706a657291b07621a8872ad8948c9394ec94988a5da11d26a3244da83d16a83d21ab4198b910f0c0c693c19326c1a301c45694ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m238422.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 40 0x50e6545836565a96545ab656715a5c74e89d75019d77289d845d53855ca1946ca595a3a595aca1983ae6990ae6991a5ca1aca5a8ed2aaa3d2ab880eeb990eeb9946eba046eba30eec29656c556b1c636b1c6b6b1cd0173cd5333ce0173ce03330838d610554b1063a5719a6675a881aacd13ba9444cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m120324.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 46 0xb9181cc5a0e1c8678accc16ed1e3a5d5e1aa06356e08e8dd1153b329eb252ac7932d0b1d2d0b252ec4023507b335a40135e40435e42a4e0d6e4f48024f58014f581c519d6e53578b5a064b622b0d629896705a4b7468147601b386bd56872acd948cae9722019a92049ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m199056.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 48 0xbb5444c5a0eec8e19dcc554bcd9326cde302d05794d0e19dd48693d5e3a505589c06256808c8d80a333110e46a1113b02d0b263506b34e0d2e519d685a064d5a364a622a4d62988462c893706a657291b07468947621a8872ad8948c9394ec94988a5da11d26a3444aa83d16a83d21a83d26ab4198b8344ab910f0c19326c1a301c4568bc45693c45694ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m199056.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 47 0xab4d02ab4d0bbb5444c5a8c1c630f1c6316ecc5153cd916ecec173cec30206356e08e8dd1153b329eb252ac7b32d0b252ec4023507b335a40135e40435e42a4e0d6e4f58014f581c519d6653578b5998045a064b622b0d6298967468147601b386bd56872add948c969722019a92049ab231a11ca6a3444bb8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m80958.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 52 0x9ab4429ab6569b4acaab519cb880eeb9045dba30eebb5444c63171c6b6b1cc5153cd5173cde302cec33305589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d62988462989462c893706a4d706a657291b07468947621a87621b0872ad8948c93988a5da11d26a3244da34442a3444aa83d16a83d21ab4198b8344ab910f0c19326c45693cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m80958.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 39 0xc5a681ccc32a2ebb0259e6440953330a033312054b12346e290ae6299ae636b6b152078d53278d603a66606b0a703a6676b88186cd539b5a5ca03ca1a05d13a06ca5a15ca1a35444a85d13bb5444c05654c0668dc1e302c4668dc480ee3556b14e3d2a620b0b72c17398ea5cab219dc08656c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m41592.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 45 0xcc554bcd8226cdc302d1e3a5d4678ad5e1aad5e3a506356e08e8dd1153b329eb252ac7932d0b252ec4023507b335a40135e42a4e0d6e4f58014f581c519d6653578b599804622b0d629896705a4b7468147601b3872acd872add948c96972201988add9a92049ab2029ab231a11ca6a3444ba86d25b8340ac0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m185934.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 50 0xb91466bb044dc4368dcc5161cc5b0bcc8153d0e19dd191a8d19384d1e3a5d5e38405589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4a706a657291b0746894872ad8948c9394ec94988a5da11d26a3244da34442a83d16a83d21b8344ab910d8b910f0c19326c1a301c4568bc45694ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m185934.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 44 0xcd816ecdd221ce017306356e08e8dd1153b32ac7932ac7b32d0b252ec4023507b335a40135e40435e42a4e0d6e4f48024f58014f581c519d66519d6e53578b5998045a064b622b0d629896705a4b7468147601b3872acd872add972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m67836.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 50 0x972c819abad6b90466ba30eeba346ebb044dcc8313cc8316cc832ecd5173cd5333ce0173ce0333cec30205589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4a7291b07468947621b0872ad8948c9394ec94988a5da3244da83d21ab4198b8344ab910d8c19326c4568bc45693c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m67836.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 47 0xc438d6c4d15cc5aae5ccc153ccc42acce15ccd916e06356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec4023507b335a40135e40435e42a4e0d6e4f48024f58014f581c519d665998045a064b622b0d629896705a4b7468147601b3872acd872add948c96972201988add9a92049ab2029ab231a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m28470.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 48 0xb838d6bb244dbb5444c43161c436a1c5a681cc554bcc5b0bccc153cd8326cd9326cde30205589c08c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4a706a657621b0872ad8948c9394ec94988a5da11d26a34442a83d16a83d21a83d26ab4198b910d8c19326c1a301c4568bc45693c5a168ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m28470.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 42 0x624b3386d6b1989656a12c9dab6302ab6d02b800e6b80466b80656b808d6c0966ec5b681c5b881cc0153cc0313cc054bcc0b0b0943331163a512146e4dcd2a52678d701a6676a88184dd53a84d13bb1444c4268dcdc30205289d10946e29bae63526b1624b0a624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m15348.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 26 0x2ab3022ec3333503a535a3a535e3a54e054b4f454b51e44453544459946e7066547296567626b186b88187588197289d9888d69a98d6a83b0aab4b0ab83ae6b91a5cc45ca1c5aca5cccd2acccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m10974.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 46 0xaf515cba346ec5a6a1c9e1aacd5233cec173d0e654d1916ed1e382d1e3a5d5e1aa06356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec4023507b335e40235e42a4e0d6e4f48024f5801519d6653578b5998045a0673622b0d6298967468147601b386bd56872acd872add948cae988add9a9204a11ca6a3444bb8340ac0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m236964.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 48 0x999ae69abd16ab454bb99444ba30eecc5654cd5173ce0173cec302d0e794d4819dd5e384d5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d68622a4d629894706a4a706a657291707468947621a8872ad8948c93988a5da11d26a3244da83d21ab4198b8344ab910f0c0c693c1a321c4568bc45693c45694c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m236964.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 45 0x37268d50678d5886565a98d6611a5c634b0b715a5c735a5c74e89d75019d75089d845d539503a5950ca595a3a595aca195eca5983ae6990ae6991a5c991a66a1aca5a8e19da8ed2aaa3d2ab990eeb99444ba346ec226b1c29654c55173c556b1c6268dcd0173ce0173ce0333cec1730438d60863a510554b619a6661a881a2cd13ba9444cf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m118866.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 49 0xaa30f1ba346ec55173c5a6a1c630eec630f1c6316ecc8153cd515ccda325cec17308e8dd1153b329eae52ac7932ac7b32d0b1d2d0b252ec4023507b335e4044e0d6e4f5804519d6e53578b5998045a0673622b0d6298967468147601b386bc9686bd56872acd872add948cae972201988add9a92049ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m79500.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 57 0xab454bb90ca5ba00eeba046eba30eebb444ac2c302c4e0eac55171c5a3a5c5a6a5c5e0eacc5153cc5794cd0173cd5173cd9168cda321ce0333cec302cec33305589c0625680a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d5a364a622a4d62988462989462c893706a4a706a65746894872ad8948c93988a5da11d26a3244da34442a83d16a83d21ab4198b8344ab910d8c0c693c19326c1a321c4568bcc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m79500.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 49 0xb151b3b910ddc4368dc4578bc8e1aaccc153ccc16eccd15ccdc302d0e19dd5e1aad5e3a506356e08e8dd1153b329eb252ac7b32d0b1d3507b335e40235e42a4e0d6e4f48024f581c519d665998045a064b622b0d629896705a4b7468147601b386bd56872add948cae972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m184476.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 48 0xb1519cb91466c4368dc45794cc8656cc8693ccc32ad0678dd0e19dd0e794d5a1a8d5e38405589c08c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a62988462c893706a4a7621a8872ad894ec94988a5da11d26a3244da34442a83d16a83d21ab40d8ab4198b8344ab910f0c0c693c19326c1a301c45694c5a0e8cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m184476.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 52 0xba30eeba346ebb3401c45221cc514bccc16eccc1aaccc793ccd15ccd515ccd5173cd5333cdd221ce016ece0333cec302cec33306356e08e8dd1153b329eae529eb252ac7932ac7b32d0b1d35e42a4e0d6e4f48024f58014f581c519d66519d6e53578b5998045a0673622b0d629896705a4b7601b3872add948c96972201988add9ab2019ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m66378.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 54 0xb900e6b91466ba00eeba30eeba346ec2c302c6b171cc5654cc8316cc832eccc32acd0173cd5173cd5333ce0173ce033305589c08c8d80a333110e46a2ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62989462c893706a4a7291707291b07468947621a8872ad8948c93988a5da11d26a3244da34442a3444aa83d21ab4198b8344ab910d8c0c693c19326c1a321c4568bc45693c5a0e8cc5321⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m66378.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 51 0xb9145cbb1444c1ab25c45ae1cc554bcc5654cc8153ccc153ccc16eccc313ccc42accc813ccd15ccdc30206356e08e8dd1153b329eb252ac7932ac7b32d0b253507b335a40135e4024e0d6e4f48024f581c519d6653564b5a064b622b0d6298967468147601b386bd56872acd872add948cae972201988add9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m9516.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 48 0xb918d8c19884c438d6c4554bc4b0eecc5794cc8153cc819dccc153ccc313ccc568cd8326cdd30105589c08c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4a729170746894872ad8948c93988a5da11d26a3244da34442a83d21a83d26ab4198b8344ac0c693c19326c1a301c1a321c45694c5a0e8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m9516.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 44 0xccc613d0e654d1916e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b252ec4023507b335e4044e0d6e4f581c519d66519d6e53564b53578b599804622b0d629896705a4b7468147601b386bc9686bd56872acd872add948c96948cae972201988add9ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m236478.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 44 0x8f4302972b9d999ae69abad6ad5173ba00eec9e3a5cc5153cec302d0e19dd4678dd4819dd5e3a505589c06256808c8d80a333110e46a2ac7b02d5b213506b34e0d2e519d685a064d622a4d629894706a4a746894872ad8948c9394ec94988a5da11d26a3444aa83d16a83d21ab40d8b8344ab910f0c19326c45693c5a0e8cc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m236478.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m356520,[input0]⟩,⟨cubeModes.m238422,[input1]⟩,⟨cubeModes.m238422,[input2]⟩,⟨cubeModes.m120324,[input3]⟩,⟨cubeModes.m199056,[input4]⟩,⟨cubeModes.m199056,[input5]⟩,⟨cubeModes.m80958,[input6]⟩,⟨cubeModes.m80958,[input7]⟩,⟨cubeModes.m41592,[input8]⟩,⟨cubeModes.m185934,[input9]⟩,⟨cubeModes.m185934,[input10]⟩,⟨cubeModes.m67836,[input11]⟩,⟨cubeModes.m67836,[input12]⟩,⟨cubeModes.m28470,[input13]⟩,⟨cubeModes.m28470,[input14]⟩,⟨cubeModes.m15348,[input15]⟩,⟨cubeModes.m10974,[input16]⟩,⟨cubeModes.m236964,[input17]⟩,⟨cubeModes.m236964,[input18]⟩,⟨cubeModes.m118866,[input19]⟩,⟨cubeModes.m79500,[input20]⟩,⟨cubeModes.m79500,[input21]⟩,⟨cubeModes.m184476,[input22]⟩,⟨cubeModes.m184476,[input23]⟩,⟨cubeModes.m66378,[input24]⟩,⟨cubeModes.m66378,[input25]⟩,⟨cubeModes.m9516,[input26]⟩,⟨cubeModes.m9516,[input27]⟩,⟨cubeModes.m236478,[input28]⟩,⟨cubeModes.m236478,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span356520 : cubeModes.m356520.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span238422 : cubeModes.m238422.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span120324 : cubeModes.m120324.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span199056 : cubeModes.m199056.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span80958 : cubeModes.m80958.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span41592 : cubeModes.m41592.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span185934 : cubeModes.m185934.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span67836 : cubeModes.m67836.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span28470 : cubeModes.m28470.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span15348 : cubeModes.m15348.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span10974 : cubeModes.m10974.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span236964 : cubeModes.m236964.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span118866 : cubeModes.m118866.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span79500 : cubeModes.m79500.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span184476 : cubeModes.m184476.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span66378 : cubeModes.m66378.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span9516 : cubeModes.m9516.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span236478 : cubeModes.m236478.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.cubeRows24
