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

namespace Seven.GateBits.cubeRows22

def input0 : Chunk := ⟨0,
      wordBlock 24 39 0x2d07335a0c6e7058547068547620b1762b8d875281948a9d948b9d94ea9d972a9d972b9d988cee9a9cd6a3209da8350aa8650aab450bb9105cc1906ec432a1c5a2a5ccc12accc75306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a32481a86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m66108.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 34 0x6a3b0a6ab8d67a30ee8acd138b43028b4b0b8f4b0ba43ca1a55173a7554bad5173b05d53c863a5c9e302c9e3a5d05654d0e19dd4819d2556b126b6b149ed2a4a3d2a6c5b0b6e01736ec17390ea5c935a5cb46ca5b50ca5b7219dd83656d880eed88656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m413436.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 43 0x7a00ee7a98d694eca5972ca5988ae69a94449a96549a9a5c9a9ae69ab656a32ca5a34d2aa838d6a86d13a86d2aab419dad0173af554bb35444b3554bb8346eb900eeb9046eb91444b9146ec0c333c0c656c19656c19a66c1a68dc1a6b1c45173c456b1c5a0eec5a881c9e302cc5b0bd063a5d0e19dd0e654d463a5d4819dd5e3a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m179427.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 40 0x6a30ee6a3b0a6ab8d683430288ed2a8ac3028acd138b4b0a8b4b0b8ec3028f4b0aa43ca1a55173a7554bac5d53ad0173af554bb0554bb05d53c863a5c8678dc9e302d05654d063a5d0e654d1e3a5d463a5d5a3a526b6b149ed2a4a3d2a6c5b0b6e017390ea5cb5019db50ca5b7219dd83656d880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m356574.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 44 0xcd0173cd5173ce016ece0333d0e654d4678ad48696d4e1aa06356e08e8dd1153b329eb252ac7b32d0b1d2ec4023507b335e4044e0d6e4f5801519d6e53578b5998045a0673622b0d629896705a4b746814872acd872add948c96972201988add9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m238476.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 50 0x9abae6b880eeb9044db91444b9946ec55171c5a68dc6b171c9e0eacc554bcd5171ce0333cec333d0e19dd0e794d1e3a5d463a5d4e19d05589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462989462c893706a4a7468947621a8872ad8948c9394ec94988a5da11d26a3244da83d16ab4198c19326c1a301ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m238476.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 46 0xb838d6c19696c456b1c4e15cc8678acc554bccc16ed0e654d1e382d5e3a506356e08e8dd29eb252ac7932d0b1d2ec40235a40135e40435e42a4f48024f58014f581c519d6653578b5998045a064b622b0d6298967468147601b386bd56872acd872add948c969722019a92049ab2029ab231a11ca6a3444ba86d25b900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m199110.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 48 0xb3554bb9044dbb244dbb444abb5444c4c168c9e0eacc554bccc333cd9326cda321d05794d0e19dd1e3a5d463a5d4678dd4819dd5a3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d629894706a4a706a657291b07468947621a8872ad8948c9394ec94988a5da11d26a83d16a83d21c0c693c5a168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m199110.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 43 0xb838d6ccc42ad0e654d1916ed5e1aad5e38206356e08e8dd1153b329eb252ac7932d0b1d2ec4023507b335a40135e4024e0d6e4f581c519d6653578b5998045a064b629896705a4b7468147601b386bd56872acd972201988add9a92049ab2019ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m185988.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 44 0xb91444bb1444ccc302d1e384d1e3a5d4819d05589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462989462c893706a4a706a657291b07468947621b0872ad8948c9394ec94988a5da11d26a3244da83d21ab4198b8344ac0c693c19326c1a301c4568bc45694c5a168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m185988.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 36 0x2ac3332ec3022ec3333503a535e3a54e054b4f554b51e44459946e5a046e62965462965670565470678d72965674678d7626b176278d86b88187588197289d9888d69a98d69ab8d6a11a5ca34b0aa83ae6a83b0ab83ae6b91ae6c0cd2ac45ca1c45d53cc5d53cc8d53cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m181614.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 28 0x29e3022d53332ec3022ec3334f454b51e44453544459946e5a046e70665472965674678d7626b176278d86b88194e89d97288197289da83b0aab4b0bb83ae6b90ae6b91a5cc43ca1c5aca5cc5d53cccd2acccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m63516.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 32 0x2ec3333503a551e44459946e5a046e62268d6226b162965470565472965472965674678d7626b187289d87588194e89d972881a11a5ca34b0ba83b0aab4b0ab83ae6b90ae6b91a5cb91ae6c0cd2ac1aca5c45ca1c45d53c5aca1cc8d53cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m24150.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 27 0x3503a535a3a535e3a553544453554b59944459946e5a046e5a346e70565472965674678d7626b176278d86b88194e89d972881a83b0aab4b0aab4b0bb83ae6b91a5cb91ae6c45ca1c5aca5cccd2acccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m11028.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 49 0xb8346eb9946ec5a6b1c8e1aac9e382cd5333d1e1aad1e3a5d4678dd48696d4e1aa06356e08e8dd1153b329eae52ac7932ac7b32d0b1d2d0b252ec4023507b335e4044e0d6e4f48024f581c519d6e53564b5998045a0673622b0d629896705a4b7468147601b3872acd872add948c96972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m237018.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 52 0x9ab3319abae6b83ca1b8846eba30eec1a68dc9e0eacd5333ce0173cec333d0678dd19384d463a5d4668dd5a3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d5a364a622a4d62988462c893706a657468947621a87621b0872ad8948c9394ec94988a5da11d26a34442a3444aa83d16a83d21ab4198b8344ac0c693c1a321c45694c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m237018.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 46 0xb838d6b9146ec8678acc515cccc653d0e1aad1e3a5d48696d5e38206356e08e8dd1153b329eb252ac7932d0b253507b335e4044e0d6e4f5801519d66519d6e53578b5998045a0673622b0d629896705a4b7468147601b386bd56872acd872add948cae972201988add9ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m180156.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 49 0xb830eeb9044db90ca5cc5654cc8656ccc302ccc693d0e19dd19384d1e3a5d4678dd4e19d05589c06256808c8d80a333110e46a2ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d629884629894706a4a7291b07468947621a87621b0872ad8948c9394ec94988a5da11d26a3444aa83d16ab4198b8344ac0c693c19326c1a301c4568bc5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m180156.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 47 0xb838d6c630f1c636b1cc554bccc813cd515cce0173cec33306356e08e8dd1153b329eae52ac7b32d0b252ec4023507b335e40235e42a4e0d6e4f48024f581c519d6e5998045a064b622b0d629896705a4b7468147601b386bc96872add948c96948cae972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m62058.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 52 0x9abae6ab419db9146eb990eeba346ac5a3a5c630eecc554bcc5794cc5b0bcc819dcc8656cd5171ce033305589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d629884629894706a4d7291b07468947621a87621b0872ad8948c9394ec94988a5da11d26a3244da34442a83d16a83d21b8344ac0c693c1a301c45694c5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m62058.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 54 0xb830f1b838d6b910ddb9146ec1e302c45221c4578bc4816ec4e15ccc515ccc5b0bcc8325ccc16eccc333ccc653cd916ecd920406356e08e8dd29eae529eb252ac7932d0b1d2d0b253507b335a40135e4044e0d6e4f48024f5804519d6653564b5998045a0673622b0d629896705a4b7601b386bd56872acd948c96948cae9a92049ab201a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m22692.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 53 0xb83ca1b900eeb90ca5b91d26bb244dbb444abb5444c0c1a8c0c898c5a0eec5a3a5cc5794cc8173cc8656ccc302cde30205589c06256808c8d810e46a1113b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62989462c893706a4a706a657291707468947621a8948c9394ec94988a5da11d26a3244da34442a83d16a83d21ab4198b8344ab910d8b910f0c19326c1a301c4568bc5a168ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m22692.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 43 0xb830f1c45221ccc16eccc333ccc65306356e08e8dd1153b329eae52ac7b32d0b252ec4023507b335e4044e0d6e4f58014f581c519d6653564b53578b5998045a064b622b0d629896705a4b7601b386bd56872add948c96972201988add9a92049ab2029ab231a11ca6a3444ba86d25b900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m9570.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 48 0xb83ca1b910eeb91444c0c0e8c19884c43326cc5654cc5794ccc173ccc302cd832605589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4a706a657291b07468947621a8872ad8948c9394ec94988a5da11d26a34442a83d16a83d21ab40d8b8344ab910d8c0c693c19326c1a301cc5321⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m9570.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 33 0x2d56b14f58815a3d2a6298d662c1737298d694ea5c9ab302a3454bab454bc1a3a5c5a3a5cc5654cc819dcc865606346e08e89d1153332ab6b12d0ae651ed2a5a078d705b0b706b0a760173875a5c948d53a83ca1a86ca5b9019dc43656c45654cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m60600.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 35 0x66b8816ab8d67ab8d68343028ac3028f4302a45d53a55173a55ca1a7554baf554bb05d53b35444b3554bc863a5c9e302d06654d0678dd1e3a5d4678dd5e3a52556b126b6b149ed2a4a3d2a6c5b0b6e017390ea5c935a5cb5019db50ca5b7219dd880eed88656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m354630.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 46 0xcc5713cc8756cd515cd0e654d1e1aad1e382d4668dd4e1aad5e20406356e08e8dd1153b32ac7932ac7b32d0b252ec4023507b335e4044e0d6e4f581c519d6653564b53578b5a064b5a0673622b0d629896705a4b7468147601b386bd56872add948cae972201988add9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m236532.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 51 0x999ae69ab2c29abae6b880eeb90ce6c1a68dc6b171c9e0eacd5173cec333d06794d0e19dd1e3a5d4678dd4e79405589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d5a364a622a4d62c893706a4a706a657468947621a8872ad8948c9394ec94988a5da11d26a34442a3444aa83d21ab4198b910f0c0c693c19326c1a301c4568bc45694c5a0e8ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m236532.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 36 0x50e6545888d65a96565a98d6715a5c74819d74e89d75019d77289d855ca19503a595aca5990ae6991a5c999ae6a8cd13a8e19da8ed2aaa3d2ab880eeb990eeb99444ba046ec556b1c626b1c6b6b1ce0173cec173cec3020838d610554b1063a575a881aacd13c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m118434.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 46 0xc452e1c5a6b1cc5754ccc333cda225cde302d0e15c06356e08e8dd1153b329eae52ac7932d0b1d35e40235e40435e42a4f48024f58014f581c519d6653578b5998045a064b5a0673622b0d629896705a4b7468147601b386bc96872acd872add948cae972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m197166.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m66108,[input0]⟩,⟨cubeModes.m413436,[input1]⟩,⟨cubeModes.m179427,[input2]⟩,⟨cubeModes.m356574,[input3]⟩,⟨cubeModes.m238476,[input4]⟩,⟨cubeModes.m238476,[input5]⟩,⟨cubeModes.m199110,[input6]⟩,⟨cubeModes.m199110,[input7]⟩,⟨cubeModes.m185988,[input8]⟩,⟨cubeModes.m185988,[input9]⟩,⟨cubeModes.m181614,[input10]⟩,⟨cubeModes.m63516,[input11]⟩,⟨cubeModes.m24150,[input12]⟩,⟨cubeModes.m11028,[input13]⟩,⟨cubeModes.m237018,[input14]⟩,⟨cubeModes.m237018,[input15]⟩,⟨cubeModes.m180156,[input16]⟩,⟨cubeModes.m180156,[input17]⟩,⟨cubeModes.m62058,[input18]⟩,⟨cubeModes.m62058,[input19]⟩,⟨cubeModes.m22692,[input20]⟩,⟨cubeModes.m22692,[input21]⟩,⟨cubeModes.m9570,[input22]⟩,⟨cubeModes.m9570,[input23]⟩,⟨cubeModes.m60600,[input24]⟩,⟨cubeModes.m354630,[input25]⟩,⟨cubeModes.m236532,[input26]⟩,⟨cubeModes.m236532,[input27]⟩,⟨cubeModes.m118434,[input28]⟩,⟨cubeModes.m197166,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span66108 : cubeModes.m66108.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span413436 : cubeModes.m413436.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span179427 : cubeModes.m179427.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span356574 : cubeModes.m356574.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span238476 : cubeModes.m238476.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span199110 : cubeModes.m199110.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span185988 : cubeModes.m185988.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span181614 : cubeModes.m181614.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span63516 : cubeModes.m63516.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span24150 : cubeModes.m24150.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span11028 : cubeModes.m11028.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span237018 : cubeModes.m237018.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span180156 : cubeModes.m180156.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span62058 : cubeModes.m62058.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span22692 : cubeModes.m22692.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span9570 : cubeModes.m9570.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span60600 : cubeModes.m60600.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span354630 : cubeModes.m354630.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span236532 : cubeModes.m236532.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span118434 : cubeModes.m118434.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span197166 : cubeModes.m197166.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows22
