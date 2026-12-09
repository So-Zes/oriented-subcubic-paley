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

namespace Seven.GateBits.cubeRows23

def input0 : Chunk := ⟨1,
      wordBlock 24 47 0xb830eebb244dbb5444c9e384cc5173cd9326cda321cde302d0e19dd19384d4678dd4819d05589c06256808c8d80a33312ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d62989462c893706a4a706a657291b07468947621a8872ad8948c9394ec94988a5da3244da34442a83d21a83d26ab4198b8344ab910f0c0c693c19326c1a301c4568bc5a0e8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m197166.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 47 0xab458ac5a6b1c630eec630f1cc5713cc574bcc5754cd5333cd916ecec202cec302cec33306356e08e8dd1153b329eb252ac7932d0b1d2d0b252ec40235e42a4f58044f581c519d6e53564b53578b5998045a064b622b0d6298967468147601b386bc96872acd872add948cae972201988add9ab231a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m79068.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 53 0xab4d13ab519cb880eebb244dc43694c5a68dc5e0eac630eec6b171cc5173cc8753ccc713cd5173cd5331cd9168cd9326cde302ce0173cec173cec33305589c08c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d629894706a4a706a4d7468947621a8872ad8948c9394ec94988a5da11d26a34442a3444aa83d16a83d21b910d8c0c693c19326c1a301c45694ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m79068.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 48 0xb91444c8678dcc5754ccc333cdc202cdc302d0e19dd0e654d1e1aad1e3a5d4e1aad5e225d5e38206356e08e8dd1153b32ac7b32d0b1d35e4044e0d6e4f58014f581c519d6653578b5a064b5a0673622b0d629896705a4b7468147601b386bd56872add948c96948cae972201988add9a92049ab2029ab231a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m184044.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 49 0xbb044dcc5173cc8173ccc713ccc753cd8326cdc168d0e19dd0e794d19384d46794d4e79405589c06256808c8d80a33311113b02ac7b02d5b213506b34e0d2e519d685a064d622a4d62988462989462c893706a4a706a657291707621a8872ad8948c9394ec94988a5da11d26a3244da34442a83d21ab40d8ab4198b8344ab910d8c0c693c19326c1a301c4568bc45694cc5321⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m184044.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 40 0xcc5754cec33306356e08e8dd1153b329eb252ac7b32d0b1d2d0b252ec4023507b335e40435e42a4e0d6e4f581c519d6e53578b5a064b622b0d629896705a4b7468147601b386bc96872add948c96948cae972201988add9ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m65946.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 53 0xab4d13b880eeb91444b91ce6ba30eebb344ac5a68dc6b6b1cc8753ccc753cd5171cdd321ce0173cec33305589c06256808c8d80a333110e46a2ac7b02d0b262d5b213506b34e0d2e519d685a364a622a4d629884706a4a7291707291b07468947621a87621b0872ad894ec94a11d26a34442a3444aa83d16a83d21ab4198b8344ab910d8c0c693c1a301c1a321c4568bc45693c45694c5a0e8cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m65946.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 47 0xb83ce1b9142ecc5754ccc333ccc613d0e1aad0e654d1e1aad1e382d4668dd4678ad4e1aad5e382d5e3a506356e08e8dd1153b329eae529eb252ac7932d0b1d2d0b252ec4023507b335e40435e42a4e0d6e4f58014f581c519d665998045a064b629896705a4b7601b386bc96872acd972201988add9a92049ab231a11ca6a3444bb8340ac0c653cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m179670.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 47 0xb830eeb90c66b9105cb91444b9146eb91ce6c8678dd05794d0678dd0e19dd191a8d1e3a5d4678dd4e19cd4e79405589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4a7291707291b07621a8872ad8948c93988a5da11d26a34442a83d16ab40d8c0c693c19326c1a301c5a0e8ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m179670.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 43 0xcc5753ccc813ce0173cec33306356e08e8dd1153b329eb252ac7b32d0b1d2d0b252ec4023507b335a40135e42a4e0d6e4f58014f581c519d66519d6e53564b5998045a0673622b0d629896705a4b7468147601b3872acd872add948c96948cae9ab201a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m61572.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 49 0x999ae6ab419dab4502ab4d28b9046eb9946ec630eec636b1ccc753cd5173cec30205589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d629894706a4a7291b07468947621a8872ad8948c9394ec94988a5da11d26a3444aa83d16a83d21ab40d8b8344ab910f0c0c693c19326c45694c5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m61572.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 52 0xbb440bc45754c5aae1cc5614cc574bcc5b0bcc8753ccc16eccc333ccc613ccc753cda201cda225cde30206356e08e8dd1153b329eae52ac7932ac7b32d0b1d2d0b252ec4023507b335a40135e4024e0d6e4f48024f5801519d66519d6e5998045a064b622b0d629896705a4b7468147601b386bc96872acd872add948cae988add9ab201a11ca6a86d25b8340ab900ddc0c653c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m22206.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 46 0xb830eeb910eebb244dbb5444c19068c48693c5a2a5c5a881c5e0eacc5173cc8716ccc118ccc173ccc753cd9326cde30205589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a364a622a4d62988462c893706a4a706a657468947621a87621b0988a5da11d26a3244da34442a83d16a83d21ab40d8c1a301c5a0e8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m22206.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 40 0x6356e08e8dd1153b329eb252ac7932ac7b32d0b253507b335e4044e0d6e4f58014f581c519d66519d6e53564b5998045a064b622b0d629896705a4b7468147601b386bc96872acd872add948c96988add9a92049ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m9084.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 45 0xb910eeccc173cccb1805589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d5a364a622a4d62988462989462c893706a4a706a657291707468947621b094ec94988a5da11d26a3244da34442a83d16a83d21ab40d8ab4198b8344ab910d8c0c693c19326c1a301c4568bc45694c5a0e8c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m9084.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 47 0xb90d25c636b1ccc1aaccc753cd5173cd5231ce0333cec173cec33306356e1153b329eae529eb252ac7932d0b252ec4023507b335e4044e0d6e4f5804519d66519d6e53564b53578b5998045a064b622b0d629896705a4b7468147601b3872add948cae972201988add9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m60114.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 24 51 0xaa30eeab419dab44c2b834cab83d61b880eec55173c5a3a5c630eec6b171cc5361cc5794cc8656ccc302ccc333ccc713cd5171cd5173ce0173cec33305589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d68622a4d62988462c893706a4a706a4d7468947621a87621b0872ad8948c93988a5da11d26a34442a83d21b8344ac0c693c19326c1a301c4568bccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m60114.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 40 0x706854746aa57620b1762b8d86b2b1948b9d94ea9d972a8d972a9d988c6e988cee9a9c549abc56a3209da8650aa8658dab450bb83c66b83ce6b90ce6b9105cc1906ec432e6c452a1c5a2a1c5a2a5cc5713cc8753ccc12a06248d08c9131112662ab6d64f490251eda562c913705b4b875b4b9a9244c19266⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m59628.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 27 0x6ecb0a8ccb0a8f5333929a66ad5d53b06444b35173b72ca1c86302c9e19dd0e78dd4e78dd5a19dd9965626b6b149ed2a4a3d2a6c5b0b6e01736e0b0b6ec17390ea5c935a5cb5019db7219dd83656d880ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m354468.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 44 0x35078d35a78d4e0d534f4d5351e65451e78d5356545998d65a08d662289d62cb0a706a5c729a5c729a6676089d76288186bca1875ca1875d539483a594e3a59723a5988ae69a9a5c9abae6a1146ea32ca1a32ca5a8619da86d2aab4d13ab4d2ab830eeb91444c0c302c0c333c19654c19656c1a6b1c436b1c5a6b1cc5173cc5333ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m179508.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 47 0x29eb0a2acb0a2d5b0b35078d4e0d534f4d2a51e65451e78d5356545996565998d65a065662289d62cb0a706a5c74689d76089d76219d76288186bca1875ca1875d5394eca59723a5972ca5988ae69a9a5c9aba66a11444a1146ea34d13a8619da86d2ab8346eb900eeb9046ec0c302c19654c19656c1a68dc1a6b1c430eec45173c456b1cc5333cc8173ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m178050.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 51 0x29eb0a2acb0b2d554b35078d4e0d534f4d5351e65451e78d5356545a06565a38d662289d62cb0a62cb0b705173706a5c729a5c729a6674619d76089d76219d76288186bae686bca1875ca1875d539483a5948ca59723a5988a669a9a5c9a9ae69aba66a11444a1146ea32ca5a34d13a830eea83d2ab830eeb900eeb9046ec0c302c0c333c19656c1a68dc1a6b1c436b1c45173cc8333ccc302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m177564.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 38 0x77219d77288194ec9d95eca597239d972c81972c9d991ae6999ae69a9a449abad6a34d0ba861a5a86d13a8ed2aa9ed2aaf554bb35444b830d6b900e6b9145cb9946eba00eeba346ec29656c430e6c45153c456a1c556b1c5a6a1c630eec636b1c6b6b1c9e302cc514bccc32acec333d5e3a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m236235.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 35 0x43289d686b0a6a30ee6a3b0a6ab8d6783ae6834b0b8b43028ec3028f5b0ba45ca1a7554bad5173b3554bc8678dd0e654d1e3a5d4e19d2556b126b6b149ed2a4a3d2a6c5b0b6e01736ec17390ea5c935a5cb46ca5b5019db50ca5b7219dd83656d880eed88656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m413382.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 39 0x588656611a66634b0b70ea5c711a66715a5c75019d77289d855ca19503a595aca195aca595e3a5990ae6991a5c999ae6a0cd13a1946ea1aca5aa3d2ab880eeba346ec29656c556b1c6268dc630eec6b6b1ce0173ce03330438d60863a510554b1063a561a881a29444a2cd13aacd13c3268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m295284.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 45 0xab4d0bb3515cb990eec196a6c556b1c5a6a1c6b6b1c9e1aac9e382d0e654d5a3a506356e08e8dd1153b32ac7932ac7b32d0b252ec4023507b335a40135e4044f58014f581c519d6e5998045a064b622b0d6298967468147601b386bd56872add948c969722019a92049ab2029ab231a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m255918.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 50 0x8f5301999ae6ab519caf554bb15173b9045dbb244dcc832ecde302ce0333cec302cec333d0e19dd4819dd5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d68622a4d629884629894706a4a7291b07468947621b0872ad8948c93988a5da11d26a3244da34442a83d16a83d21ab4198b910d8c0c693c1a321c4568bc45694c5a168ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m255918.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 36 0x686b0a6a30ee6a3b0a6ab8d67a00ee7a98d68b4b0a8b4b0b8f43028f5b0ba45ca1a55173a7554bad0173af454bb15173c8e19dd05654d0e654d1e3a5d5a3a52556b126b6b149ed2a4a3d2a6c5b0b6e01736ec17390ea5cb46ca5b5019db50ca5b7219dd83656d880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m360894.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 44 0xcd5333cdd221d1e3a5d4678ad5e1aa06356e08e8dd1153b329eb252ac7932ac7b32d0b252ec4023507b335e4044e0d6e4f58014f581c519d66519d6e53578b5998045a064b622b0d629896705a4b7468147601b386bd56872acd872add972201988add9ab2029ab231a11ca6a3444bb8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m242796.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 50 0xaf554bba046eba346ebb3442c6b6b1cc8313cc8316ce0173cec302d06794d0e19dd0e794d19384d5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d62989462c893706a4a706a657468947621a8872ad8948c9394ec94988a5da11d26a3244da34442a83d21b8344ab910d8c0c693c19326c1a301c4568bc45694cc5321⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m242796.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m197166,[input0]⟩,⟨cubeModes.m79068,[input1]⟩,⟨cubeModes.m79068,[input2]⟩,⟨cubeModes.m184044,[input3]⟩,⟨cubeModes.m184044,[input4]⟩,⟨cubeModes.m65946,[input5]⟩,⟨cubeModes.m65946,[input6]⟩,⟨cubeModes.m179670,[input7]⟩,⟨cubeModes.m179670,[input8]⟩,⟨cubeModes.m61572,[input9]⟩,⟨cubeModes.m61572,[input10]⟩,⟨cubeModes.m22206,[input11]⟩,⟨cubeModes.m22206,[input12]⟩,⟨cubeModes.m9084,[input13]⟩,⟨cubeModes.m9084,[input14]⟩,⟨cubeModes.m60114,[input15]⟩,⟨cubeModes.m60114,[input16]⟩,⟨cubeModes.m59628,[input17]⟩,⟨cubeModes.m354468,[input18]⟩,⟨cubeModes.m179508,[input19]⟩,⟨cubeModes.m178050,[input20]⟩,⟨cubeModes.m177564,[input21]⟩,⟨cubeModes.m236235,[input22]⟩,⟨cubeModes.m413382,[input23]⟩,⟨cubeModes.m295284,[input24]⟩,⟨cubeModes.m255918,[input25]⟩,⟨cubeModes.m255918,[input26]⟩,⟨cubeModes.m360894,[input27]⟩,⟨cubeModes.m242796,[input28]⟩,⟨cubeModes.m242796,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span197166 : cubeModes.m197166.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span79068 : cubeModes.m79068.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span184044 : cubeModes.m184044.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span65946 : cubeModes.m65946.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span179670 : cubeModes.m179670.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span61572 : cubeModes.m61572.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span22206 : cubeModes.m22206.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span9084 : cubeModes.m9084.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span60114 : cubeModes.m60114.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span59628 : cubeModes.m59628.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span354468 : cubeModes.m354468.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span179508 : cubeModes.m179508.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span178050 : cubeModes.m178050.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span177564 : cubeModes.m177564.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span236235 : cubeModes.m236235.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span413382 : cubeModes.m413382.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span295284 : cubeModes.m295284.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span255918 : cubeModes.m255918.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span360894 : cubeModes.m360894.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span242796 : cubeModes.m242796.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.cubeRows23
