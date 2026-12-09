module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows19

def input0 : Chunk := ⟨0,
      wordBlock 24 37 0x66b8d66ab8d6834b0b8acd138b43028b4b0b8f43028f5b0ba43ca1a7554bac5d53ad5173af554bb15173c8678dc9e3a5d05654d0678dd1e3a5d4678dd5e3a52556b126b6b149ed2a4a3d2a6c5b0b6e01736ec17390ea5c935a5cb46ca5b5019db50ca5b7219dd83656d880eed88656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m374088.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 47 0xb151b3c4e15cc5a68dc6b6b1c9e1aacc5333cd5333cda201d0e1aad4e19dd4e1aad5e1aa06356e08e8dd1153b32ac7932ac7b32d0b1d2ec40235e42a4f48024f581c519d66519d6e5998045a064b5a0673622b0d629896705a4b7468147601b3872acd872add948c969722019ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m255990.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 48 0xb1519cba046ec4e0eacc8316cd9326cda168cde302d05794d0e794d4678dd4e79405589c08c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d62988462c893706a4d706a657291b07468947621a8872ad8948c93988a5da11d26a34442a3444aa83d26ab4198b8344ab910f0c19326c4568bc45694c5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m255990.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 40 0x745814745894b8640db8644dcc3226cc3326975c81975ca1b3454b04e89d05089d06054b0903a50a03331103a512346e299ae64ded2a62b881703a6686cd53a06ca5a35444a85d13bb5444c03656c0e654c1e302c4668dc480eecde3023556b14e3d2a620b0b72c17398ea5ca10ca5ab219dc08656c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m216624.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 36 0x8acd138b43028b4b0b8f43028f5b0ba45d53ac554bad5173af554bb0554bb05d53b15173b3554bc863a5c8e19dd0678dd0e19dd1e3a5d4e19dd5e3a52556b126b6b149ed2a4a3d2a6c5b0b6e01736e0b0b6ec17390ea5c935a5cb46ca5b5019db50ca5d83656d88656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m360966.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 44 0xb151b3bb340ac45154cc5313cdc302cdd221d0e19dd4678dd5e3a506356e08e8dd1153b329eb252ac7932d0b1d2ec40235e40435e42a4f581c519d6653578b5998045a0673622b0d629896705a4b7468147601b386bd56872acd872add948cae9722019ab2029ab231a11ca6a3444bb8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m203502.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 46 0xb15173b1519cbb044dc5e0eacc8316cd8326cda168cda321cdc168d05794d0e19dd46794d5e3a506256808c8d80a333110e46a2ac7b02d0b262d5b214e0d2e519d685a064d629884706a4d706a657291b07621a8872ad8948c9394ec94988a5da11d26a3244da34442a83d16a83d26b8344ab910f0c0c693c19326c1a301c4568bc5a168cc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m203502.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 40 0x6356e08e8dd1153b329eb252ac7932ac7b32d0b252ec4023507b335a40135e42a4e0d6e4f48024f581c519d66519d6e53578b5998045a064b622b0d629896705a4b7468147601b386bd56872acd872add948c96972201988add9a92049ab231a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m199128.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 46 0xbb5444cde302d0e794d191a8d1e3a5d5e38405589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4d706a657291b07468947621a87621b0872ad8948c9394ec94a3244da34442a83d16a83d26ab4198b8344ab910d8b910f0c19326c1a321c4568bcc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m199128.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 46 0xbb4402bb5444c5aae5c6316ecd515ccd5173cd916ecda201cec30206356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec40235e42a4e0d6e4f48024f581c519d66519d6e53578b5998045a0673622b0d629896705a4b7468147601b386bd56872acd872add948cae972201988add9a92049ab231a11ca6a3444ba86d25b8340ac1a325c43696cc5221⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m81030.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 51 0xbb20d8bb5444c5a881c6b6b1cc5153cc5173cc5333cd5173cd9168cd9326cde302cec30205589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d5a364a622a4d62988462c893706a657291b07468947621a8872ad8948c93988a5da11d26a3244da34442a83d16a83d26ab4198b8344ab910f0c0c693c19326c1a301c4568bc45694cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m81030.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 41 0x745ca1975ca198e654b86654cc3b0a04e89d06054b0953330a03331103a512046e12054b12346e299ae636b6b153278d606b0a62b881703a66848d5386cd53a03ca1a05d13a35444a85d13bb5444c03656c05654c0668dc1e302c4668dcde3023556b14e3d2a620b0b72c17398ea5ca10ca5ab219dc08656c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m41664.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 42 0x6356e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b252ec4023507b335a40135e42a4e0d6e4f48024f581c519d66519d6e53578b5998045a064b5a0673622b0d629896705a4b7468147601b386bd56872acd872add948cae972201988add9a92049ab231a11ca6a86d25b8340ab900ddc0c653c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m186006.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 46 0xb9044dbb044dc5a881cc5b0bcc8153d0e794d1938405589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d622a4d62988462c893706a4d706a657291b07621a87621b0872ad8948c9394ec94988a5da3244da34442a83d16a83d26ab4198b8344ab910d8b910f0c0c693c19326c1a301c4568bc5a168ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m186006.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 45 0xbb340abb4402c438d6c5a6a5ccc173ccd15ccda201cde30206356e08e8dd1153b329eb252ac7932d0b1d35e42a4e0d6e4f48024f581c519d66519d6e53578b5a064b622b0d629896705a4b7468147601b386bd56872acd872add948cae9722019a92049ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m28542.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 47 0xbb044dc5a6a8cc5173cc554bcc8316ccc568cd8326cd9168cdc30206256808c8d810e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4d706a657468947621a87621b0872ad8948c93988a5da11d26a34442a83d16a83d26b8344ab910d8b910f0c0c693c19326c1a301c4568bc45694cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m28542.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 39 0x66b8d66a30ee6ab8d6834302834b0b8acd138b43028b4b0b8ecd138ecd538f43028f5b0ba55173a7554bac5d53af554bb0554bb15173c863a5c8e19dc9e302d063a5d06654d0678dd0e19dd463a5d4e19d2556b126b6b149ed2a4a3d2a6c5b0b6e0b0b6ec17390ea5cb46ca5b50ca5b7219dd83656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m355134.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 47 0xb151b3c45154cc5333ccc793cd515ccd5333d0e1aad1e382d1e3a5d4678dd5e1aa06356e08e8dd1153b329eae52ac7932ac7b32d0b1d2d0b252ec40235e42a4e0d6e4f5804519d66519d6e53564b5998045a064b5a0673622b0d629896705a4b7468147601b386bc96872acd948c96948cae972201988adda11ca6a3444ba86d25b8340ab900ddc0c653cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m237036.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 49 0x9abae6b1519cb830cab83ca1ba346ec45321c9e0eac9e384cc5161cc5694ccc693d0678dd0e19dd4678dd4e79405589c06256808c8d80a333110e46a1113b02ac7b03506b34e0d2e519d685a364a622a4d62988462c893706a657291707468947621a8872ad894ec94988a5da11d26a3444aa83d16ab4198b8344ab910f0c0c693c1a301c4568bc45694c5a0e8cc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m237036.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 40 0x5886565ab8d6611a5c71517375019d75089d85aca59503a5950ca595e3a595eca5991a5c999ae6a1aca5a8e19da8ed2aaa30eeb9946eba30eeba346ec2268dc226b1c29656c556b1c630eecd5333ce01730438d60838d60863a510554b1063a5619a6661a881a2cd13aacd13ba9444c3268dc7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m118938.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 48 0xb15173b9145cb9146ec5a68dccc32accc333cda201cde204d0e15cd0e654d1e382d1e3a5d4e1aad5a3a506356e08e8dd1153b329eb252ac7932d0b252ec40235a40135e42a4e0d6e4f48024f581c519d6e5998045a064b622b0d629896705a4b7468147601b386bc96872add948c96948cae988add9a92049ab231a11ca6a3444ba86d25b900ddc0c653c1a325cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m197670.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 48 0xbb244dc4e0eac9e384cc8656ccc313d19384d46694d4e694d5e3a505589c06256808c8d80a33311113b02ac7b02d5b213506b34e0d2e519d685a064d5a364a62c893706a4d706a657291b07468947621a87621b0872ad894ec94988a5da11d26a3244da34442a83d16ab4198b8344ab910d8b910f0c0c693c19326c1a301c4568bc45694c5a0e8cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m197670.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 48 0xba30eeba30f1ba346eccc32accc333cd515ccd5173cd5333cec173cec33306356e08e8dd1153b329eae529eb252ac7932ac7b32ec4023507b335a40135e42a4e0d6e4f48024f581c519d66519d6e53578b5998045a064b5a0673622b0d6298967468147601b386bc96872add948c96972201988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m79572.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 53 0xa9519cb880eeb90ca5ba046eba30eeba346ebb244dc19666c2c302c45794c480eec4e0eac4e694c5a6a5c5e0eac636b1c6b171cc5654cc8656cc8693ccc333cd5173cd5333cd9326ce0173cec30205589c06256808c8d810e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d62988462c893706a4d7468947621a8872ad894ec94988a5da11d26a3244da34442a83d26b8344ab910d8c19326⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m79572.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 40 0x975c81975ca198ed2ab86ca5cc36560488d604e89d06054b0888d60903a50953330a03331103a512054b290ae64ded2a53278d605b0b62b881703a6676b88186cd539b5a5ca03ca1a05d13a06ca5a15ca1a35444a85d13c03656c06654c1e302c4668dc480ee4e3d2a72c17398ea5ca10ca5ab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m40206.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 43 0xb151b3b8346ec45154cc5333d0e19dd1e3a5d5e38206356e08e8dd1153b32ac7932ac7b32d0b1d2d0b2535e40435e42a4e0d6e4f581c519d665998045a064b622b0d629896705a4b7601b386bc96872acd872add948cae972201988add9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m184548.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 47 0xcc8656cc8693ccc693cd8326cdc168cdc302d1e384d1e3a5d46694d46794d5e384d5e3a505589c06256808c8d80a33311113b02ac7b02d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4d706a657291707468947621a8872ad8948c93988a5da11d26a3244da34442a3444aa83d16a83d26b910f0c0c693c1a301c4568bc5a0e8ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m184548.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 43 0xccc153ccd15ccd816ecdc302cec302cec33306356e08e8dd1153b329eae529eb252ac7932ac7b32d0b1d3507b335a40135e42a4e0d6e4f5804519d66519d6e53578b5998045a0673622b0d629896705a4b74681486bc96872acd872add948c96948cae972201988adda11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m66450.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 50 0xa8e19dab454bb90ca5ba346ec19666c4b0eec5a3a5c630eecc5654cc5794cc8316cc8656ccc1a8cd5173ce0173cec30205589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d622a4d629884629894706a4d706a657291707468947621a87621b0872ad8948c9394ec94988a5da83d16a83d26ab40d8b8344ab910d8b910f0c0c693c4568bc5a0e8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m66450.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 49 0xc4b16ec5a681c5a6a5cc515cccc153ccc173ccc32acd916ecdc302cde204cde30206356e08e8dd1153b329eb252ac7932ac7b32d0b1d3507b335a40135e42a4f48024f58044f581c519d6653564b53578b5998045a064b5a0673622b0d629896705a4b7468147601b386bc96872acd872add9722019ab2029ab231a11ca6a3444ba86d25b8340ac0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m27084.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m374088,[input0]⟩,⟨cubeModes.m255990,[input1]⟩,⟨cubeModes.m255990,[input2]⟩,⟨cubeModes.m216624,[input3]⟩,⟨cubeModes.m360966,[input4]⟩,⟨cubeModes.m203502,[input5]⟩,⟨cubeModes.m203502,[input6]⟩,⟨cubeModes.m199128,[input7]⟩,⟨cubeModes.m199128,[input8]⟩,⟨cubeModes.m81030,[input9]⟩,⟨cubeModes.m81030,[input10]⟩,⟨cubeModes.m41664,[input11]⟩,⟨cubeModes.m186006,[input12]⟩,⟨cubeModes.m186006,[input13]⟩,⟨cubeModes.m28542,[input14]⟩,⟨cubeModes.m28542,[input15]⟩,⟨cubeModes.m355134,[input16]⟩,⟨cubeModes.m237036,[input17]⟩,⟨cubeModes.m237036,[input18]⟩,⟨cubeModes.m118938,[input19]⟩,⟨cubeModes.m197670,[input20]⟩,⟨cubeModes.m197670,[input21]⟩,⟨cubeModes.m79572,[input22]⟩,⟨cubeModes.m79572,[input23]⟩,⟨cubeModes.m40206,[input24]⟩,⟨cubeModes.m184548,[input25]⟩,⟨cubeModes.m184548,[input26]⟩,⟨cubeModes.m66450,[input27]⟩,⟨cubeModes.m66450,[input28]⟩,⟨cubeModes.m27084,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span374088 : cubeModes.m374088.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span255990 : cubeModes.m255990.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span216624 : cubeModes.m216624.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span360966 : cubeModes.m360966.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span203502 : cubeModes.m203502.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span199128 : cubeModes.m199128.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span81030 : cubeModes.m81030.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span41664 : cubeModes.m41664.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span186006 : cubeModes.m186006.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span28542 : cubeModes.m28542.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span355134 : cubeModes.m355134.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span237036 : cubeModes.m237036.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span118938 : cubeModes.m118938.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span197670 : cubeModes.m197670.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span79572 : cubeModes.m79572.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span40206 : cubeModes.m40206.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span184548 : cubeModes.m184548.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span66450 : cubeModes.m66450.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span27084 : cubeModes.m27084.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows19
