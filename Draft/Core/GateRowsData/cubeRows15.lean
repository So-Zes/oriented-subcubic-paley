module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows15

def input0 : Chunk := ⟨1,
      wordBlock 24 45 0xbb244dbb444ac01326c5e0eacc8693cd9326cdc30205589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a657291707468947621a8872ad8948c9394ec94988a5da34442a83d16a83d26ab40d8ab4198b8344ab910d8c0c693c19326c1a301c4568bcc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m29244.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 37 0xb800eeb80ca5cc0173cc03a5cc054bcc0656cc078dcc0b0b04a89d04b8d60943330963a512146e12554b293ae652678d72517376a88184dd53a84d13a9619dbb1444cdc30205289d0a433310946e3526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m16122.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 30 0x10e19d1151732ec3333503a535a3a535e3a551946e53554b5a046e62965670565470678d74678d76078d7626b186b8d687289d87588194889d972881a11a5ca34b0ba83b0ab83ae6b91a66c45ca1c45d53c5aca5cccd2acccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m11748.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 37 0x2a36b1526d2a855a5c2d5a5c4f588151eca55a36b16298d662c1737298d6746b0a94ea5c94ed2a9ab302a3219da3454bab454bb83ca1c190eec1a3a5c5a3a5cc565406346e08e89d1153332ab6b12d0ae651ed2a5a078d706b0a760173875a5c948d53a86ca5b9019dc43656cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m67152.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 32 0x5a36b16298d662c173746b0a86b30294ea5c9ab302a3219da3454bab454bb83ca1c190eec5a3a5cc865606346e08e89d1153332ab6b12d0ae651ed2a5a078d705b0b706b0a760173875a5c948d53a83ca1a86ca5b9019dc43656c45654cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m10290.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 41 0x9abae69b5a5ca34d13a35444a83cd6a8650aa8e19da8ed2aa9019daa30eeab450bb830eeb8346eb8846eb90ce6b9105cb91444b91ce6ba00eebb5444c0668dc0c302c0c333c1a68dc1a6b1c1e302c2268dc2c333c432a1c432e6c436b1c452a1c4574bc45753c636b1c6b6b1cc5713cc8173cc8753ccc12acec173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m79059.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 44 0xb3554bc5515ccd515ccda201d0e654d1e1aad1e382d4e1aa06356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec4023507b335a40135e42a4e0d6e4f48024f581c519d665998045a0673622b0d629896705a4b7468147601b386bc96872acd872add948c969722019ab231a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m256206.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 48 0x9b4ad8af554bb880eeba30eebb20d8c6b171c9e384cd0173cd9168cda168ce0333cec333d0e654d4e794d5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d62c893706a657291b07468947621a8872ad8948c93988a5da11d26a3244da83d16ab40d8b8344ab910f0c0c693c19326c4568bc5a0e8ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m256206.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 38 0x5a98d674819d74889d74e19d75019d77289d855ca195a3a595aca5990ae6991a5c991ae6999ae6a1946ea8ed2aaa30eeaa3d2ab880eeb990eeba30eec2268dc55173ce0173cec1730438d604554b10554b1063a5619a6661a881719a66a2cd13aacd13ba9444c3268dc34302c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m138108.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 38 0x851ae604e89d0953330a03331103a512346e299ae636b6b14ded2a52078d52278d53278d603a66605b0b62b88172017376b881848d5386cd539b5a5ca35444a85d13a9019dc05654c0668dc1e302c4668dc480eecde3023556b14e3d2a620b0b72c17398ea5ca10ca5ab219dc08656c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m98742.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 40 0x8f4302988ae6988cee9abae69abcd6ab4d13ad0173b0554bb05d53b35444b830eeb8346eb83c56b83c66b9105cb91c66b91ce6c0c333c0c713c1a68dc1a6b1c1c302c4268dc45753c4b0eec5a68dc863a5c8678dc9e302cc5713cc8333ccc302ccc753cdc302d0678dd1e3a5d4678dd4e19dd5a3a5d5e3a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m184035.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 38 0x6a30ee6ab8d68ac3338b43028c8d53a45ca1a55ca1a7554bac5d53af554bb0554bb05d53b15173b35444c8678dc8e19dc9e3a5d063a5d0678dd4678dd5a3a52556b126b6b149ed2a4a3d2a6c5b0b6e01736e0b0b6ec17390ea5c935a5cb5019db50ca5b7219dd83656d880eed88656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m361182.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 46 0xb9946ecec333d0e1aad1e3a5d4678dd5e20406356e08e8dd1153b329eae52ac7932ac7b32d0b1d2d0b252ec40235a40135e4044e0d6e4f581c519d6653578b5998045a064b5a0673622b0d629896705a4b7601b3872acd872add948c96972201988add9a92049ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m243084.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 56 0xb35541b880eebb10d8c0268dc45753c9e384cd5173cdc168d0e794d19384d1e3a5d4678dd4e19dd4e794d5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d62988462989462c893706a4d706a657291707291b07468947621b0872ad8948c93988a5da11d26a3244da3444aa83d16a83d26ab40d8ab4198b8344ab910d8b910f0c0c693c19326c4568bc5a168cc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m243084.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 45 0xb151b3b83ce6c45754c4d15ccc5754cda325cdc202d0e1aad1e382d4678dd5e1aa06356e08e8dd1153b329eb252ac7932d0b1d2ec40235a4014f48024f5804519d6e53578b5998045a064b622b0d629896705a4b7468147601b386bd56872acd948cae972201988add9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m203718.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 45 0xb0644db15173bb044dc4c168c5e0eac9e384cd8326d063a5d0e19dd4e79405589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a364a62988462c893706a4d706a65729170746894872ad894ec94988a5da11d26a3244da34442a83d26ab4198b8344ac0c693c19326c1a301c4568bc45694c5a0e8cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m203718.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 47 0xba346ec4b16ec4b696cc5754ccd15ccdd204cde302cde325cec33306356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec40235e40435e42a4e0d6e4f581c519d6653578b5998045a064b622b0d6298967468147601b386bd56872acd872add948c96948cae972201988add9ab2029ab231a11ca6a3444ba86d25b8340ac0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m85620.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 49 0xa9ed2aab519cba30eebb044dc5e0eac636b1c6b171cc570bcc5753cc8326cc8753cd5173cdc302cec33305589c0625680a333110e46a1113b02ac7b03506b34e0d2e519d685a064d622a4d629894706a657468947621a87621b0872ad8948c93988a5da11d26a3444aa83d16a83d26ab4198b8344ab910d8b910f0c0c693c1a301c4568bc45694c5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m85620.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 35 0xb800eeb8046ecc0173d4078d04a89d08b8d60943331163a512146e12554b293ae636a6b14dcd2a604b0b701a6672517376a88184dd53a02ca5a04d13a31444a9619dc0268dc4b0ee29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m190596.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 46 0xbb440bccc333cde302d0e654d1e1aad1e382d4678d06356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec4023507b335a4014e0d6e4f48024f581c519d6653564b5998045a064b622b0d629896705a4b7468147601b386bc96872acd872add972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m199344.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 42 0xb35541c9e384d0e654d1e3a5d4e794d5e38405589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a657291707468947621a8872ad8948c93988a5da11d26a3244da34442a83d16ab40d8b8344ab910f0c0c693c19326c4568bc5a0e8cc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m199344.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 49 0xba346ebb440bbb5444c5aae5c6b0f1cc5754cd5173cda201ce0333cec302cec33306356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec4023507b335e42a4f5804519d66519d6e53578b5998045a064b622b0d629896705a4b7468147601b386bc96872acd872add948cae972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m81246.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 49 0x9b4ad8aa3d2eab4d2ab880eeba30eec556b3c6268dc636b1cc5713cd0173cde302cec33305589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d62c893706a657291707468947621a8872ad8948c9394ec94988a5da11d26a3244da3444aa83d16ab4198b8344ab910f0c0c693c19326c1a321c4568bc5a0e8cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m81246.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 40 0xc592e604e89d05089d06054b0953330a033312046e12054b12346e290ae6299ae64ded2a52078d53278d603a66603b0a605b0b62b881703a6676b881848d539b5a5ca05ca1a05d13a06ca5a35444a85d13bb5444c0668dc1e302c4668dcde3023556b14e3d2a72c17398ea5ca10ca5ab219dc08656c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m41880.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 45 0xb91444bb1404ccc333d05793d0e1aad0e654d5a3a5d5e1aad5e20406356e08e8dd1153b329eae529eb252ac7932d0b1d2d0b252ec40235a40135e4044e0d6e4f48024f581c519d6653578b5998045a0673622b0d629896705a4b7601b386bc9686bd56872add948cae9722019ab2029ab231a11ca6a3444ba86d25b900ddc0c653cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m186222.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 49 0xb830eec5a6b1c9e384cc812ecc8716cdd321d063a5d0e794d19384d46794d5e38405589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a364a622a4d62988462989462c893706a657291707291b07468947621a8872ad8948c93988a5da11d26a3244da34442a3444aa83d16ab4198b8344ab910f0c19326c1a301c4568bc5a168ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m186222.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 41 0xcc5754ccd15ccd816ecdd221cec33306356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec4023507b335e40435e42a4e0d6e4f5804519d6e53578b5998045a064b5a0673622b0d629896705a4b7468147601b3872acd872add948c969722019a92049ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m68124.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 49 0xab4d13c5a881cc8753ccc568ccc753cccb18cd5173ce0173cec33305589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b3519d685a064d622a4d62c893706a4d706a657291707291b07468947621a87621b0872ad8948c93988a5da11d26a3444aa83d16a83d26ab40d8ab4198b8344ab910d8b910f0c0c693c1a301c4568bc45694c5a0e8c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m68124.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 46 0xbb440bcc570bcc5713cc574bcc5754ccc302ccc333ccd15ccda20106356e08e8dd1153b329eb252ac7932d0b1d2ec40235e4044f48024f58044f581c519d66519d6e53578b599804622b0d629896705a4b7468147601b386bd56872acd872add948c96948cae9722019a92049ab2029ab231a11ca6a3444ba86d25b900ddc0c653c1a325c43696cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m28758.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 47 0xbb044dc5a881cc554bcc570bcc5753ccc568cd8326cdc30205589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d622a4d629894706a4d706a657291707468947621a8872ad8948c93988a5da11d26a3244da34442a83d16a83d26ab40d8b8344ab910d8b910f0c0c693c19326c1a301c45694c5a0e8cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m28758.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m29244,[input0]⟩,⟨cubeModes.m16122,[input1]⟩,⟨cubeModes.m11748,[input2]⟩,⟨cubeModes.m67152,[input3]⟩,⟨cubeModes.m10290,[input4]⟩,⟨cubeModes.m79059,[input5]⟩,⟨cubeModes.m256206,[input6]⟩,⟨cubeModes.m256206,[input7]⟩,⟨cubeModes.m138108,[input8]⟩,⟨cubeModes.m98742,[input9]⟩,⟨cubeModes.m184035,[input10]⟩,⟨cubeModes.m361182,[input11]⟩,⟨cubeModes.m243084,[input12]⟩,⟨cubeModes.m243084,[input13]⟩,⟨cubeModes.m203718,[input14]⟩,⟨cubeModes.m203718,[input15]⟩,⟨cubeModes.m85620,[input16]⟩,⟨cubeModes.m85620,[input17]⟩,⟨cubeModes.m190596,[input18]⟩,⟨cubeModes.m199344,[input19]⟩,⟨cubeModes.m199344,[input20]⟩,⟨cubeModes.m81246,[input21]⟩,⟨cubeModes.m81246,[input22]⟩,⟨cubeModes.m41880,[input23]⟩,⟨cubeModes.m186222,[input24]⟩,⟨cubeModes.m186222,[input25]⟩,⟨cubeModes.m68124,[input26]⟩,⟨cubeModes.m68124,[input27]⟩,⟨cubeModes.m28758,[input28]⟩,⟨cubeModes.m28758,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span29244 : cubeModes.m29244.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span16122 : cubeModes.m16122.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span11748 : cubeModes.m11748.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span67152 : cubeModes.m67152.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span10290 : cubeModes.m10290.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span79059 : cubeModes.m79059.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span256206 : cubeModes.m256206.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span138108 : cubeModes.m138108.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span98742 : cubeModes.m98742.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span184035 : cubeModes.m184035.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span361182 : cubeModes.m361182.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span243084 : cubeModes.m243084.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span203718 : cubeModes.m203718.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span85620 : cubeModes.m85620.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span190596 : cubeModes.m190596.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span199344 : cubeModes.m199344.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span81246 : cubeModes.m81246.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span41880 : cubeModes.m41880.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span186222 : cubeModes.m186222.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span68124 : cubeModes.m68124.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span28758 : cubeModes.m28758.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.cubeRows15
