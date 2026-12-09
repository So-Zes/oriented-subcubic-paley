module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows25

def input0 : Chunk := ⟨0,
      wordBlock 24 38 0x50678d50e6545a965470ea5c715a5c74819d74e19d75019d845ca1855ca19503a595aca5991ae6999ae6a8cd2aa9ed2aaa3d2ab880eeb99444ba30eec556b1c6268dc626b1cd0173cd0333cd5173ce0173ce0333cec1730838d610554b1063a5719a6675a881aacd13ba9444c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m118380.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 49 0xab458aba346ec4e15cc630f1c636b1cc5614cc5713ccc613cd5231cd916ecde302cec33306356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec4023507b335e42a4e0d6e4f58044f581c519d6e53564b5998045a064b622b0d6298967468147601b386bd56872acd872add948c96972201988add9ab2029ab231a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m79014.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 51 0xab519cb910e6ba00eebb244dc45753c63171c6b171c6b6b1cc5153cc832ecd5173cd9326cde302cec30205589c08c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d62988462c893706a4a706a657468947621a87621b0872ad8948c93988a5da11d26a3244da34442a83d16a83d21ab40d8b8344ab910f0c0c693c19326c45694c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m79014.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 51 0xb83ce6b910e6ccc16eccd15cd0e19dd5e1aad5e225d5e3a506356e08e8dd1153b329eae52ac7932ac7b32d0b252ec40235a4014e0d6e4f58014f581c519d66519d6e53578b5998045a064b622b0d629896705a4b7468147601b386bc9686bd56872acd872add948c96948cae972201988add9ab2019ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m183990.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 47 0xcc5153cc8153cc8716d0e794d191a8d19384d4678d05589c08c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d5a364a622a4d62988462989462c893706a4a706a657291b07621b0872ad8948c93988a5da11d26a3244da34442a3444aa83d21a83d26ab40d8b8344ab910f0c0c693c19326c1a321c4568bc45694c5a0e8cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m183990.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 46 0xc636b1cc8616ccc153ccc313ccc613cd816ecdd204ce0233cec30206356e08e8dd1153b329eb252ac7932ac7b32d0b252ec4023507b335e4024e0d6e4f5801519d6653564b5998045a064b622b0d629896705a4b7468147601b386bc96872acd872add948cae972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc1a325c43696cc5221⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m65892.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 50 0xb900e6ba00eeba30eecc812ecc8153cc8316cc8753cd5171cd5173cdd301ce0173cec30205589c0a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a364a622a4d629884629894706a657291b07468947621a8872ad8948c9394ec94988a5da11d26a34442a83d16a83d21a83d26ab40d8b8344ac0c693c19326c1a321c4568bc45693c45694c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m65892.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 43 0xccc153ccc313ccc32a06356e08e8dd1153b329eb252ac7932ac7b32d0b252ec4023507b335a40135e42a4e0d6e4f48024f581c519d66519d6e53564b5998045a064b622b0d6298967468147601b386bc96872acd872add948c96972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m9030.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 42 0xccc75305589c0a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462989462c893706a4d706a657291b07468947621b0872ad8948c9394ec94988a5da11d26a3244da34442a83d16a83d26ab40d8b8344ab910d8c0c693c19326c1a301c4568bc45693c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m9030.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 36 0x475881683ae66a3b0a6ab8d68b43028ecd53a45ca1a55173a7554bb05d53b35444b3554bc9e302c9e3a5d063a5d0678dd1e3a5d4819dd5e3a52556b126b6b149ed2a4a3d2a6c5b0b6e01736e0b0b6ec17390ea5c935a5cb46ca5b50ca5b7219dd83656d880eed88656d990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m354414.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 45 0xcc5231cc5333cd515ccd5231d1e3a5d463a5d4678ad4869606356e08e8dd1153b32ac7932ac7b32d0b1d2d0b252ec4023507b34f48024f58014f581c519d66519d6e5a064b5a0673622b0d629896705a4b7468147601b3872acd872add948c96948cae9722019ab2029ab231a11ca6a3444ba86d25b8340ab900ddc1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m236316.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 51 0xad5173b90466b910e6b9146eba346ec556b1c630eec9e384cec173cec302d0e794d1e3a5d4e794d5e38405589c06256808c8d80a333110e46a2ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d629894706a4a706a657621a87621b0872ad8948c9394ec94988a5da11d26a3244da3444aa83d16a83d21b910d8b910f0c0c693c19326c1a301c4568bc45694ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m236316.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 45 0x6356e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b252ec40235a40135e40435e42a4f48024f58014f581c519d66519d6e53578b5998045a064b5a0673622b0d629896705a4b7468147601b386bd56872acd872add948c96948cae9722019a92049ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m196950.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 49 0xbb244dc5a6b1ccc313cd9326cda321cde302d05794d0e794d19384d1e3a5d463a5d5e3a505589c08c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62c893706a4a706a657291b07468947621a8872ad8948c9394ec94988a5da3444aa83d16a83d21a83d26b8344ab910d8b910f0c19326c1a301c45693c5a168ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m196950.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 45 0xccc302cdc302cdd221d0e654d1e3a5d4e1aad5e1aad5e20406356e08e8dd1153b32ac7932ac7b32d0b252ec4023507b335a40135e42a4e0d6e4f58014f581c519d66519d6e5998045a064b5a0673629896705a4b7468147601b386bd56872acd872add948cae972201988add9ab2029ab231a3444ba86d25b8340ac0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m183828.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 47 0xb91444c43161cc8316cd8326cdc168d0e19dd0e794d19384d4679405589c06256808c8d80a333110e46a1113b02ac7b03506b34e0d2e519d685a064d629884629894706a4a706a657468947621a87621b0872ad894ec94988a5da11d26a3244da34442a83d16a83d21ab4198b8344ab910f0c0c693c19326c1a301c4568bc45693c45694cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m183828.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 40 0x6356e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b253507b335e40435e42a4f58014f581c519d66519d6e53578b5998045a064b622b0d629896705a4b7468147601b386bd56872acd872add948c96972201988add9ab202a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m179454.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 47 0xb90466b91444c5a881d0e19dd19384d1e384d1e3a5d4678dd4e79405589c06256808c8d80a333110e46a2ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d629884629894706a4a7291b07468947621a87621b0872ad8948c9394ec94988a5da3244da34442a83d16a83d21ab4198b8344ab910d8b910f0c0c693c19326c45693cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m179454.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 46 0xcc5333cc8696d1e382d4668dd5e382d5e3a506356e08e8dd1153b329eae52ac7932ac7b32d0b252ec4023507b335e40235e40435e42a4e0d6e4f48024f581c519d66519d6e53578b5998045a064b5a0673629896705a4b7468147601b386bc96872acd872add948c96988add9ab201a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m177996.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 49 0xb91470ccc153ccc333ccc693d05794d19384d1e384d1e3a5d4668dd5e3a505589c06256808c8d80a33311113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d62988462c893706a4a706a657291707291b07468947621a8872ad8948c93988a5da11d26a3244da34442a83d16a83d21ab40d8b8344ab910f0c0c693c1a301c1a321c4568bc45694c5a0e8cc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m177996.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 42 0xccc333d5e204d5e38206356e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b252ec40235e40435e42a4f58014f581c519d66519d6e53564b5998045a064b5a0673622b0d6298967468147601b386bc9686bd56872add948c96948cae9722019a92049ab231a11ca6a3444bb8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m177510.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 42 0xb90ce6cc8153ccc753d0e19dd0e794d5e38405589c08c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a62988462c893706a4a706a657291707621a87621b0872ad8948c9394ec94988a5da11d26a3244da34442a83d16a83d21b910d8c0c693c19326c1a301c4568bc45694ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m177510.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 25 0x558a10a330a10e4542556b126b6b129eb2a35079d4a3d2a4e0d7353565c5998e66e01736e0b0b6ec1737468a586bcb190ea5c935a5c988aeeb46ca5b5019db7219db83456cc530bd880ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m354360.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 32 0x76218d7628b19abad6a32c81a34d02a34d0ba8618db910e6b9145cc1966ec1a681c1a6a5c430e6c45153cc8313ccc153ccc32a0558a10a330a10e45429eb2a2ec55335079d4e0d7353565c5998e67468a586bcb197238d988aeeb83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m236262.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 33 0xa1145ca8618dab4d02ab4d0bb830e6b910e6c0c32ac19644c1a681c1a6a5c430e6c4514bc45153c5a681c5a6a1cc5153ccc153ccc32a0558a10a330a10e45429eb2a2ec55335079d4e0d7353565c5998e67468a586bcb197238d988aeeb83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m196896.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 33 0xa32c81a34d02a8618dab4d0bb830d6b900e6b910e6b9145cc0c32ac19644c1966ec1a681c1a6a5c430e6c5a6a1cc514bcc8153ccc313ccc32a0558a10a330a10e45429eb2a2ec55335079d4e0d7353565c5998e67468a586bcb197238d988aeecc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m183774.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 43 0x22c6542abd13419ca151ea66622d2a6a3b0b7053a5832b0a834a5c845ca5a116b1a55ca5a868d6a8e0eec4354bc63173c8e0eed0e65606254b1113a53506b14e0d2a622b0b729173988a5cab419dc5a0ee05589d06354b08e8d61153a529eae653578d622b0a629881706a6686bd53a11ca1a34444a83d13c0c654c1a302c4568d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m238404.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 20 0x97289d9888d69a98d6a34444c1a30206317308e0ee2ab33351e46e6296b162c65470578d87589da32b0aa34a5ca83b0ba86ae6c19ca1c43d53c45ca5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m181542.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 20 0x76278d9728819888d69a98d69ab8d6a34444a83d13b91a5cb91ae6c4568dcccd2a08e0ee11519d2ab33351e46e6296b162c65470578da83b0bc19ca1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m63444.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 21 0x76078d97289d9888d69ab8d6ab4b0ab91a5cc1a302c5aca1cc8d53cccd2a06317308e0ee2ab3336296b162c65470578da32b0aa34a5ca86ae6c19ca1c45ca5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m24078.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m118380,[input0]⟩,⟨cubeModes.m79014,[input1]⟩,⟨cubeModes.m79014,[input2]⟩,⟨cubeModes.m183990,[input3]⟩,⟨cubeModes.m183990,[input4]⟩,⟨cubeModes.m65892,[input5]⟩,⟨cubeModes.m65892,[input6]⟩,⟨cubeModes.m9030,[input7]⟩,⟨cubeModes.m9030,[input8]⟩,⟨cubeModes.m354414,[input9]⟩,⟨cubeModes.m236316,[input10]⟩,⟨cubeModes.m236316,[input11]⟩,⟨cubeModes.m196950,[input12]⟩,⟨cubeModes.m196950,[input13]⟩,⟨cubeModes.m183828,[input14]⟩,⟨cubeModes.m183828,[input15]⟩,⟨cubeModes.m179454,[input16]⟩,⟨cubeModes.m179454,[input17]⟩,⟨cubeModes.m177996,[input18]⟩,⟨cubeModes.m177996,[input19]⟩,⟨cubeModes.m177510,[input20]⟩,⟨cubeModes.m177510,[input21]⟩,⟨cubeModes.m354360,[input22]⟩,⟨cubeModes.m236262,[input23]⟩,⟨cubeModes.m196896,[input24]⟩,⟨cubeModes.m183774,[input25]⟩,⟨cubeModes.m238404,[input26]⟩,⟨cubeModes.m181542,[input27]⟩,⟨cubeModes.m63444,[input28]⟩,⟨cubeModes.m24078,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span118380 : cubeModes.m118380.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span79014 : cubeModes.m79014.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span183990 : cubeModes.m183990.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span65892 : cubeModes.m65892.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span9030 : cubeModes.m9030.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span354414 : cubeModes.m354414.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span236316 : cubeModes.m236316.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span196950 : cubeModes.m196950.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span183828 : cubeModes.m183828.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span179454 : cubeModes.m179454.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span177996 : cubeModes.m177996.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span177510 : cubeModes.m177510.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span354360 : cubeModes.m354360.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span236262 : cubeModes.m236262.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span196896 : cubeModes.m196896.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span183774 : cubeModes.m183774.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span238404 : cubeModes.m238404.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span181542 : cubeModes.m181542.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span63444 : cubeModes.m63444.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span24078 : cubeModes.m24078.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows25
