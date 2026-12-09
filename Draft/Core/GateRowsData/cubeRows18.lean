module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows18

def input0 : Chunk := ⟨0,
      wordBlock 24 33 0x3503a535a3a535e3a54f454b4f554b53554b5994445a046e5a346e6226b170565470678d72965674678d76078d76278d86b88187289d94e89d9728819888d69ab8d6a11a66a34b0ba83ae6a86b0ab91a5cc0cd2ac1aca5c45d53cc5d53cc8d53cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m30648.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 19 0xb91ae6c09656c5aca5c5b0eecccd2a29b3022ed3333523a54e454b53644459b46e74078d86d88197689d9898d6ab6b0ab80ae6c5bca1cc0d53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m17526.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 44 0x9a9a449abad6a34d02a8cd13a8e19da8ed2aaa30eeaa3d2aab454bb83ca1b880eeb90173b910e6b91466ba046eba30eec0c32ac19666c1966ec1a681c1a6a5c2268dc226b1c29656c4268dc430e6c4514bc45153c4b0eec556b1c5a3a5c636b1c6b6b1cc5654cc8153cc819dcc8656ccc32acd0333cd5333ce0333cec173cec302cec333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m66369.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 47 0xb0554bb151b3ba346ec556b1c636b1cdc302cec302d063a5d0e1aad0e654d4678d06356e08e8dd1153b329eb252ac7b32d0b1d2ec4023507b335e40435e42a4e0d6e4f48024f581c519d66519d6e53578b5a064b622b0d629896705a4b7468147601b3872add948cae988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m243516.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 54 0xb83ca1ba00eeba346ebb10d8c45794cc5654cc8656cdc168cdc302ce0173cec333d06794d4678dd5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d629884629894706a657291707468947621a87621b0872ad8948c9394ec94988a5da11d26a34442a3444aa83d16a83d26ab4198b8344ab910f0c0c693c19326c1a301c4568bc45694c5a0e8ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m243516.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 40 0x5a965671517374e19d75089d855ca1950ca595a3a595e3a595eca5983ae6990ae6991a5ca1aca5a8e19da8ed2aa9ed2aaa30eeaa3d2ab99444ba346ec226b1c29656c6268dc630eec6b6b1cd0173cd0333cd53330438d604554b0863a510554b619a6661a881719a6675a881a2cd13aacd13c3268dc34302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m125418.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 48 0xb830d6b83466b910e6bb20ddc556b1cc514bccc153ccc793cda201cdc302cdd204cde225cec17306356e08e8dd1153b329eb252ac7b32d0b1d35a40135e42a4f5804519d66519d6e53578b5998045a064b5a0673622b0d6298967468147601b386bc96872add948cae972201988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m86052.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 53 0xb83ca1b90ca5ba00eebb044dbb10d8c45794c4e0eac4e694c55173c6b171cc5654cc8693ccc1a8cd0173cda32105589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d62988462989462c893706a657291b07621a87621b0872ad8948c9394ec94988a5da11d26a34442a3444aa83d26ab40d8ab4198b8344ab910d8c0c693c1a301c1a321c5a0e8cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m86052.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 35 0xa12c9db80ca5c0966ec5b681cc0656cc078dd403a506554b08b8d60963a51163a512554b701a6676a881a04d13a31444a84d13bb1444c0268dcdc30205289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m191028.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 39 0xb80466b8054bc5b681cc0313cc03a5cc065604a89d08b8d60943331163a512146e12554b293ae636a6b14dcd2a52678d604b0b9b1a5ca02ca5a31444a84d13c01656c1c302c4268dc4b0ee05289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5cab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m72930.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 44 0x9abac1b0554bb151b3b910e6b91466c4d15cccc153d063a5d0e1aad5e1aad5e3a506356e08e8dd1153b329eb252ac7932ac7b32d0b1d35a40135e42a4e0d6e4f48024f581c519d6653564b5a0673622b0d629896705a4b7468147601b386bc9686bd56872acd872add948c96948cae9a92049ab202a11ca6a3444bc0c653c1a325cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m186654.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 45 0xb90ca5cc8656cdc168cdc302d06794d1e384d5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a364a622a4d629884706a657291707468947621a87621b0872ad8948c9394ec94988a5da34442a83d16a83d26ab4198b8344ab910d8b910f0c0c693c1a321c4568bc5a0e8cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m186654.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 40 0xb9145cba346ec636b1cd5173cdd221cec302cec33306356e08e8dd1153b329eae52ac7b32d0b252ec4023507b335e4044f581c519d6653564b5a0673622b0d629896705a4b7468147601b386bd56872add948c96972201988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m68556.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 49 0x9a9af0ab454bb83ca1b90173ba30eebb3442c4b0eec5a3a5c6b6b1cc5654cc819dcc8316ccc1a8cec30205589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d629884629894706a4d7291707468947621a8872ad894ec94988a5da11d26a34442a3444aa83d26ab4198b8344ab910f0c0c693c1a301c1a321c45694c5a0e8cc5321⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m68556.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 48 0xb83466b838d6b930f1c1ab25c1e325c5a881c5aae5cc5313cc554bcc5b0bccc153ccc1aa06356e08e8dd1153b329eb252ac7932d0b1d2ec40235e4044e0d6e4f581c519d66519d6e53564b5998045a064b622b0d629896705a4b7468147601b386bc96872acd872add948cae972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m29190.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 44 0xc5e0eacc8656ccc693cda321cdc302cde30205589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d5a364a62988462c893706a4d706a657468947621a8872ad8948c9394ec94988a5da11d26a3244da34442a83d26ab4198b8344ab910f0c19326c1a301c1a321c45694c5a0e8c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m29190.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 33 0xb80ca5cc0153cc0313cc054bcc0656cc078d1163a512554b4dcd2a52678d62a881701a6676a88184dd53a84d13bb1444c01656c1c30205289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m16068.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 39 0x5545c0a38b110e32a2d5a5c350a6635e4444f58815a36b16298d662c1737298d6746b0a86b30294ed2a988d139ab302a3219da3454bab454bb83ca1c190eec1a3a5c5a3a5cc565406346e08e89d1153332ab6b12d0ae651ed2a5a078d705b0b760173875a5c948d53a86ca5b9019dc43656cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m67098.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 20 0x8e89d1153332ab6b13526b14e4d2a51ed2a624b0b706b0a72d173760173875a5c989a5ca12ca5a83ca1ab619db9019dc09656c45654c5b0eecc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m14610.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 48 0xcc5614ccc613ccd15ccd816ecda201cda225cdd204cde225cec33306356e08e8dd1153b329eae52ac7932ac7b32d0b252ec4023507b335e40435e42a4e0d6e4f5804519d66519d6e53564b5998045a064b622b0d629896705a4b7468147601b386bd56872acd872add948c96972201988add9a92049ab231a11ca6a3444ba86d25b8340ac0c653c1a325c43696cc5221⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m85566.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 46 0xaa30eeb900e6c55173c5a6a5c636b1c6b171cc5753cc8153cde302cec30205589c06256808c8d80a333110e46a1113b02ac7b03506b34e0d2e519d685a064d622a4d629894706a4d706a657291b07468947621b0872ad8948c9394ec94988a5da11d26a3444aa83d16a83d26ab40d8b8344ab910d8b910f0c0c693c1a321c45694c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m85566.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 37 0xab6d02b800e6b80466c5b681c9b302cc0153cc0313d403a5d4078d06554b08b8d61163a5293ae636a6b152678d601a66604b0b62a88172517384dd53a02ca5a31444a84d13a9619dc01656c0268dc1c30205289d0a433310946e29bae63526b14e4d2a53678d86dd53989a5cc5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m190542.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 44 0xbb4402cc574bcc5b0bccc12acd916ecda20106356e08e8dd1153b329eb252ac7932ac7b32d0b252ec40235e40435e42a4f58044f581c519d66519d6e53578b5998045a064b622b0d629896705a4b7468147601b386bc9686bd56872add948cae972201988add9ab231a11ca6a3444ba86d25b900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m28704.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 47 0xc5a881cc5153cc5753cc8716ccc118ccc568cdc30205589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4d706a657291707291b07468947621b0872ad8948c9394ec94988a5da11d26a3244da34442a83d16ab40d8b8344ab910d8b910f0c19326c1a301c4568bcc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m28704.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 37 0x86d6b1ab6d0ab800d6b80466b808d6b80cd6c5b681c5b6a1c5bae6cc014bcc0313cc054bcc0b0b08b8d61163a512554b52678d604b0b76a881a02ca5bb1444cdc30205289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m15582.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 45 0xc636b1ccc153ccc1aaccc613ccd15ccd816ecdd204cec30206356e08e8dd1153b329eae529eb252ac7932ac7b32d0b1d2ec4023507b335e4044e0d6e519d6e53564b53578b5998045a0673622b0d6298967468147601b386bd56872acd872add948cae972201988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m66612.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 49 0xaa30eeab454bb91158bb10d8c2c6b3c4d694c62171c63171c636b1cc5654cc5794cc8316ccc1a8cd5173cdc168cdd301ce017305589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d629894706a657291707291b07468947621b0872ad894ec94988a5da11d26a3244da83d16ab4198b910d8c0c693c1a301c4568bc5a0e8ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m66612.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 42 0x72d95386d373b800e6b80466b8054bb80cd6c5b2e6c5b681cc0313cc03a5cc068dcc074bcc078d04b8d606554b08b8d60943331163a512146e293ae6604b0b701a6676a8819b1a5ca02ca5a31444c1c302c4268dc4b0ee05289d10946e29bae63526b14e4d2a53678d72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m14124.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 24 0xb80c56c01266cc070b06248d0a433311126629bae62ab6d635a4814e4d2a4f490251eda553678d62c90262c91372d17386dd53875b4ba12ca5a32481ab619dc09656c19244c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m13638.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 42 0x9b5a5ca55ca1a7554bab4d0bab4d13ab4d2ab0554bb05d53b15173b35444b830d6b830e6b8346eb900e6b900eeb90466b9046eb910e6c0c333c19656c19666c1a68dc1a6a5c1e302c45153c4668dc480eec5a681c5a68dc863a5c8e19dc9e3a5cc514bcc5333ccc153ccc32ad0e654d463a5d4678dd4819dd5a3a5d5e3a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m196941.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m30648,[input0]⟩,⟨cubeModes.m17526,[input1]⟩,⟨cubeModes.m66369,[input2]⟩,⟨cubeModes.m243516,[input3]⟩,⟨cubeModes.m243516,[input4]⟩,⟨cubeModes.m125418,[input5]⟩,⟨cubeModes.m86052,[input6]⟩,⟨cubeModes.m86052,[input7]⟩,⟨cubeModes.m191028,[input8]⟩,⟨cubeModes.m72930,[input9]⟩,⟨cubeModes.m186654,[input10]⟩,⟨cubeModes.m186654,[input11]⟩,⟨cubeModes.m68556,[input12]⟩,⟨cubeModes.m68556,[input13]⟩,⟨cubeModes.m29190,[input14]⟩,⟨cubeModes.m29190,[input15]⟩,⟨cubeModes.m16068,[input16]⟩,⟨cubeModes.m67098,[input17]⟩,⟨cubeModes.m14610,[input18]⟩,⟨cubeModes.m85566,[input19]⟩,⟨cubeModes.m85566,[input20]⟩,⟨cubeModes.m190542,[input21]⟩,⟨cubeModes.m28704,[input22]⟩,⟨cubeModes.m28704,[input23]⟩,⟨cubeModes.m15582,[input24]⟩,⟨cubeModes.m66612,[input25]⟩,⟨cubeModes.m66612,[input26]⟩,⟨cubeModes.m14124,[input27]⟩,⟨cubeModes.m13638,[input28]⟩,⟨cubeModes.m196941,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span30648 : cubeModes.m30648.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span17526 : cubeModes.m17526.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span66369 : cubeModes.m66369.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span243516 : cubeModes.m243516.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span125418 : cubeModes.m125418.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span86052 : cubeModes.m86052.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span191028 : cubeModes.m191028.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span72930 : cubeModes.m72930.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span186654 : cubeModes.m186654.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span68556 : cubeModes.m68556.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span29190 : cubeModes.m29190.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span16068 : cubeModes.m16068.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span67098 : cubeModes.m67098.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span14610 : cubeModes.m14610.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span85566 : cubeModes.m85566.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span190542 : cubeModes.m190542.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span28704 : cubeModes.m28704.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span15582 : cubeModes.m15582.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span66612 : cubeModes.m66612.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span14124 : cubeModes.m14124.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span13638 : cubeModes.m13638.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span196941 : cubeModes.m196941.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows18
