module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix01112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows14

def input0 : Chunk := ⟨0,
      wordBlock 24 39 0xa126b1ab6444b80d53b8946ec24333c5b881cc068dcc0b0bced33304a89d04b8d60963a512146e12554b36a6b1601a6662a8819b1a5ca04d13a31444a84d13c01656c4b0eecdc30205289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m75090.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 24 0x86b8d687289d875881a83b0aa86b0aab4b0bb91a66b91ae6c09656c45d53c5aca5c5b0ee29b3022ed3333523a54e454b53644459b46e72d65474068dab6b0ab80a66c5bca1cc0d13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m18228.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 36 0x70ea5c74e19d75019d950ca595e3a595eca5983ae6990ae6991ae6999a66a8cd2aa9ed2aaa30eeaa3d2ab880eeba046eba30eec55173c630eec6b6b1cd0173cd5333ce0173cec1730838d610554b1063a561a881719a6675a881a29444a2cd13aacd13ba9444c3268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m144588.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 38 0x952ca5976b9d99bae6ac0d53b80ce6cc0753ced333d4078d12554b293ae64dcd2a52678d601a66604b0b72517376a88184dd53a02ca5a04d13a9619dbb1444c0268dc4b0eecdc30205289d0a433310946e29bae63526b14e4d2a53678d72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m249564.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 47 0xb83c66b83ce6bb440bc620f1c6b0f1cc5713cc5754ccc12accd15ccd5173cda225cec17306356e08e8dd1153b329eae529eb252ac7b32d0b252ec4023507b335a40135e42a4e0d6e4f48024f581c519d6e53564b5998045a0673622b0d6298967468147601b3872add948cae9722019a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m87726.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 50 0xa3450bab450bb90ce6c1a881c55173c5a881c636b1c6b171cc5753cc812ecc8753cd0173cdd321cec173cec33305589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d62989462c893706a657291b07468947621b0872ad8948c93988a5da11d26a3244da3444aa83d26ab40d8b8344ab910f0c0c693c19326c1a321c45694c5a168ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m87726.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 12 0x29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m15555.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 38 0x97678d9890ee989656b3619db36444b80656b80ce6c9b302cc0753cc0b0bd403a5d4078d08b8d60963a512554b52678d601a66604b0b76a881a02ca5a04d13c01656c0268dcdc30205289d0a433310946e29bae63526b14e4d2a53678d72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m192702.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 36 0xb808d6cc054bced33304a89d08b8d60943331163a512146e12554b293ae636a6b14dcd2a52678d604b0b701a6684dd539b1a5ca02ca5a9619dc01656c4268d05289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m74604.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 37 0xa1289dab650ab80656b80ce6c0946ec5b881c5bae6cc0b0b08b8d60963a512554b293ae6604b0b701a6672517376a8819b1a5ca02ca5a84d13a9619dc01656c4268dc4b0ee05289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5cab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m35238.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 34 0x35e3a54e054b51946e51e44453544453554b59946e5a346e6226b162965670565470665472965674678d76068d76078d86b8d687289d87588194e89d97289d9888d6a11a66a34b0ba83ae6a86b0ab83ae6b91a66c0cd2ac1aca5c43ca1c45d53c5aca5cc8d13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m30864.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 20 0xab619db91ae6c09656c5b0eecccd2acccd5329b3022ed3333523a54e454b53644459b46e72d65474078d86d88197689d9898d6ab6b0ab80a66cc0d53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m17742.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 37 0x5ab8d671517374e19d75019d855ca19503a5950ca595e3a595eca5983ae6990a66991ae6999a66999ae6a8e19da9ed2aaa30eeb9946ec226b1c29656c55173c556b1c630eec6b6b1ce01730438d60838d60863a510554b61a881719a6675a881a2cd13aacd13ba9444c3268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m125634.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 38 0xc5b302cc0753cc078d04a89d08b8d60943331163a512146e293ae636a6b14dcd2a52678d601a66604b0b72517376a88184dd539b1a5ca02ca5a04d13a84d13a9619dc01656c0268dc4268dc4b0ee05289d0a433310946e29bae63526b14e4d2a53678d72d17386dd53989a5cab619dc5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m73146.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 42 0xc636b1ccc1aaccc793cd5173cec33306356e08e8dd1153b329eb252ac7b32d0b252ec4023507b335e42a4e0d6e4f581c519d6e53564b53578b5998045a0673622b0d629896705a4b7468147601b386bc96872add948cae972201988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m68772.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 48 0xa3454bb83d61bb10d8bb1444c1a881c226b1c2c333c438d6c5a881cc5753cc5794cccb18cd517305589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d622a4d629894706a657291707291b07468947621b0872ad894ec94988a5da11d26a3444aa83d26ab40d8ab4198b8344ab910f0c0c693c1a321c45694c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m68772.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 35 0x976b9db80d13b80d53c0946ec5bae6cc0753cc078d04b8d612554b604b0b701a6672517376a881a02ca5a04d13a84d13a9619dbb1444c4268dc4b0ee05289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m16284.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 21 0x29bae62ab6d63526b14e4d2a51eda553678d624b0b62c913705b4b72d17386dd53875b4b989a5ca12ca5a3248da86da5ab619dc09656c19266c436d6c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m72660.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 22 0x29bae62ab6d63526b135a4814e4d2a4f490251eda553678d624b0b62c913705b4b72d17386dd53875b4b9a9244a12ca5a3248da86da5ab619dc09656c19266c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m15798.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 46 0xb1115cb838d6c4668dc8c1aacc554bcda201d0e654d1e3a5d4e1aad5e3a506356e08e8dd1153b329eb252ac7932d0b2535a40135e40435e42a4f48024f58044f581c519d6653578b5a0673622b0d629896705a4b74681486bd56872acd948c96948cae9a92049ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m205662.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 45 0xbb1444bb244dc9e0eacd8326cda168d0e794d19384d1e3a5d4819dd5e38405589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d62988462c893706a657291b07468947621a8872ad8948c9394ec94988a5da11d26a34442a83d16a83d26ab4198b8344ac0c693c1a301c4568bc5a168cc5321⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m205662.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 32 0x35e3a54f554b51946e51e4445994445a046e62268d6226b162965670565470665470678d7296567626b186b88187288187289d94889d94e89d972881a11a5ca11a66a34b0ba83b0aab4b0bb91a5cc0cd13c1aca5c45ca1c45d53c5aca5cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m30702.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 45 0x9b1a5cb9946ece0233d0678dd0e654d1e3a5d463a5d4e1aa06356e08e8dd1153b329eae529eb252ac7932ac7b32d0b1d2ec4023507b335a40135e4044e0d6e4f4802519d6e53564b5998045a064b622b0d629896705a4b7468147601b386bc96872acd872add948c969722019ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m243570.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 50 0x9b0a5d9b3acaa1ad28b83ca1b880eeb990eebb1444c296b0c8678dc9e384ce0173d05794d0e794d1e3a5d5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a364a622a4d629884706a4d706a657291707468947621a8872ad8948c93988a5da11d26a34442a3444aab40d8b8344ab910d8c0c693c1a301c4568bc45694cc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m243570.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 41 0x760b0b762881875ca1988ae6988d539a9a669ab6569aba669b1a5ca11444a1146ea3289da34d13a34d2aa838d6a86d2aa9619dab454bab4d13b838d6b900eeb90ca5b91444c0c302c19444c19a66c1a3a5c1a881c4268dc430eec438d6c43ae6c4554bc5a3a5c5a6b1c5a881cc5173cc5b0bcc8173cc8656ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m9561.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 42 0xb838d6cc554bcdc202d1e3a5d5e1aa06356e08e8dd1153b329eae529eb252ac7932d0b1d2ec4023507b335a40135e42a4e0d6e4f48024f58044f581c519d6653578b5a064b622b0d629896705a4b7468147601b386bd56872acd948cae972201988add9ab231a11ca6a3444ba86d25b900ddc0c653c1a325c43696cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m186708.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 46 0xb830eec5a881cc8693cdc302cdd321d0e654d19384d4e794d5e38405589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d629884706a4d7291707468947621a8872ad8948c9394ec94988a5da11d26a3244da34442a83d16ab40d8ab4198b8344ab910f0c0c693c1a301c4568bc5a168ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m186708.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 42 0x9b1a5ca8ed2ab9946ec4b16ec636b1cdc302cec33306356e08e8dd1153b329eae529eb252ac7b32d0b1d2ec4023507b335a40135e42a4e0d6e4f5804519d6e53578b5a064b622b0d629896705a4b7468147601b386bc96872add948c96972201988add9a9204a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m68610.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 54 0x9b0a5d9b3acaa22d28a9e0eab880eeb990eebb10d8bb1444c116b0c19884c6b6b1cc819dccc333cdc302ce0173ce0333cec30205589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d629894706a4d7291707468947621a87621b0872ad8948c9394ec94988a5da11d26a3444aa83d16ab4198b8344ab910f0c19326c1a321c4568bc5a0e8cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m68610.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 49 0xb838d6b9146ebb440bc1e325c4578bc4e15cc5a68dcc554bcc5b0bccc333ccc653ccd15ccd8325cd9226cda325cde32506356e1153b329eae52ac7932d0b252ec4023507b335e4044e0d6e4f58044f581c519d6e53564b5998045a0673622b0d629896705a4b7468147601b386bd56872acd948cae972201988add9ab2029ab231a11ca6a3444ba86d25c0c653c1a325c43696⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m29244.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m75090,[input0]⟩,⟨cubeModes.m18228,[input1]⟩,⟨cubeModes.m144588,[input2]⟩,⟨cubeModes.m249564,[input3]⟩,⟨cubeModes.m87726,[input4]⟩,⟨cubeModes.m87726,[input5]⟩,⟨cubeModes.m15555,[input6]⟩,⟨cubeModes.m192702,[input7]⟩,⟨cubeModes.m74604,[input8]⟩,⟨cubeModes.m35238,[input9]⟩,⟨cubeModes.m30864,[input10]⟩,⟨cubeModes.m17742,[input11]⟩,⟨cubeModes.m125634,[input12]⟩,⟨cubeModes.m73146,[input13]⟩,⟨cubeModes.m68772,[input14]⟩,⟨cubeModes.m68772,[input15]⟩,⟨cubeModes.m16284,[input16]⟩,⟨cubeModes.m72660,[input17]⟩,⟨cubeModes.m15798,[input18]⟩,⟨cubeModes.m205662,[input19]⟩,⟨cubeModes.m205662,[input20]⟩,⟨cubeModes.m30702,[input21]⟩,⟨cubeModes.m243570,[input22]⟩,⟨cubeModes.m243570,[input23]⟩,⟨cubeModes.m9561,[input24]⟩,⟨cubeModes.m186708,[input25]⟩,⟨cubeModes.m186708,[input26]⟩,⟨cubeModes.m68610,[input27]⟩,⟨cubeModes.m68610,[input28]⟩,⟨cubeModes.m29244,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span75090 : cubeModes.m75090.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span18228 : cubeModes.m18228.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span144588 : cubeModes.m144588.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span249564 : cubeModes.m249564.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span87726 : cubeModes.m87726.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span15555 : cubeModes.m15555.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span192702 : cubeModes.m192702.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span74604 : cubeModes.m74604.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span35238 : cubeModes.m35238.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span30864 : cubeModes.m30864.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span17742 : cubeModes.m17742.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span125634 : cubeModes.m125634.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span73146 : cubeModes.m73146.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span68772 : cubeModes.m68772.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span16284 : cubeModes.m16284.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span72660 : cubeModes.m72660.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span15798 : cubeModes.m15798.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span205662 : cubeModes.m205662.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span30702 : cubeModes.m30702.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span243570 : cubeModes.m243570.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span9561 : cubeModes.m9561.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span186708 : cubeModes.m186708.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span68610 : cubeModes.m68610.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span29244 : cubeModes.m29244.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows14
