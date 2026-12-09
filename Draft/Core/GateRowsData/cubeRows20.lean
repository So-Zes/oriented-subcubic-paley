module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix01121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows20

def input0 : Chunk := ⟨1,
      wordBlock 24 46 0xbb5444c4e0eac5a3a5c5a681c5a68dc5e0eacc8656cd832605589c06256808c8d810e46a1113b02ac7b02d5b213506b3519d685a364a622a4d629884629894706a4d7291b07468947621a8872ad894ec94988a5da11d26a34442a83d16a83d26ab40d8ab4198b8344ab910d8b910f0c0c693c1a301c1a321c4568bc45694c5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m27084.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 39 0xb8054bb80ca5cc0173cc0313cc03a5cc0656cc078d04a89d08b8d60943331163a512146e12554b4dcd2a701a6676a88184dd539b1a5ca02ca5a31444a84d13a9619dc4268dc4b0eecdc3020a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m13962.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 42 0xcc554bccc15306356e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b252ec4023507b335e40435e42a4e0d6e4f58044f581c519d66519d6e53564b5a064b5a0673622b0d629896705a4b7601b386bc96872acd872add948c96948cae988add9ab2029ab231a11ca6a3444ba86d25b900ddc0c653c1a325c43696cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m9588.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 46 0xab48c2c5a541ccc313cd8326cdc302cdd32105589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d622a4d62988462c893706a4d7291707621a8872ad8948c9394ec94a11d26a34442a3444aa83d16a83d26ab4198b8344ab910d8b910f0c0c693c19326c1a301c1a321c4568bc45694c5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m9588.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 38 0x725b0ba96ca5c4b65635e4444f588151eca55358815a36b15a3d2a6298d662c1737298d6746b0a7600ee86b30294ea5c94ed2a988d139ab302a3219dab454bb90173b90ca5c1a3a5cc5654cc819d06346e08e89d1153332ab6b12d0ae651ed2a5a078d705b0b760173875a5cb9019dcc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m8130.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 42 0xd0e1aa06356e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b252ec4023507b335a40135e42a4e0d6e4f48024f581c519d66519d6e53578b5998045a064b5a0673622b0d629896705a4b74681486bc96872acd872add948c96948cae972201988add9a92049ab231a11ca6a3444bb8340ac0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m197184.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 44 0xb830e6bb5444cd9168cde302d19384d1e3a5d4668dd4e794d5e38405589c06256808c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d62988462c893706a4d706a657291b07468947621a8872ad8948c93a11d26a34442a3444aa83d16a83d26ab40d8b8344ab910f0c0c693c19326c1a301c4568bcc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m197184.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 47 0xc6316ecce15ccd5333cd916ecda225cde325cec173cec30206356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec40235e40435e42a4f58044f581c519d66519d6e53564b5998045a064b622b0d629896705a4b7468147601b386bd56872acd872add948cae972201988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m79086.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 52 0xba00eeba046ec480eec5a6a5cc8753cd5333cd9326cde302ce0333cec30205589c0a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d622a4d62988462989462c893706a4d706a657291707291b07468947621a87621b0872ad8948c93988a5da11d26a3244da34442a83d16a83d26ab40d8ab4198b8344ab910d8b910f0c0c693c19326c4568bc45694c5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m79086.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 42 0x745814745894b8640db8644dcc3226cc332672c953975ca1a10133ab258dc0809dc08333c592e604e89d06054b0888d60953330a03331103a512046e12346e290ae6299ae636b6b1606b0a623b0a62b881848d53a03ca1a05d13a35444a85d13c0e654c1e302c4668d3556b14e3d2a72c17398ea5cab219dc08656c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m39720.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 46 0xb910e6cc5333cdd221d0e1aad1e3a5d5e38206356e08e8dd1153b32ac7932d0b252ec4023507b335e40435e42a4e0d6e4f58044f581c519d66519d6e53564b5998045a064b5a0673622b0d629896705a4b7601b386bc9686bd56872acd872add948cae972201988add9a92049ab202a11ca6a3444ba86d25b900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m184062.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 47 0xb91444cc5153ccc302d1e3a5d46794d4819d05589c06256808c8d80a333110e46a1113b02d0b263506b34e0d2e519d685a064d5a364a622a4d62988462989462c893706a4d706a657291707291b07621a8872ad894ec94988a5da3244da34442a3444aa83d16a83d26ab40d8ab4198b910d8b910f0c0c693c19326c1a301c4568bc45694c5a0e8c5a168ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m184062.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 43 0xc4b16eccc153ccc333ccd15ccdd22108e8dd1153b329eb252ac7932d0b1d3507b335a40135e42a4f48024f58044f581c519d6e53564b5998045a064b5a0673622b0d629896705a4b7468147601b386bd56872acd872add948cae9722019a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m26598.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 46 0xbb5444c48693c5a2a5c5a68dc5a6a8cc5153cc574bcc8716ccc753cd8326cde30205589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462989462c893706a4d706a657291707468947621a8872ad894ec94988a5da34442a3444aa83d16a83d26ab40d8b910f0c1a301c4568bc5a168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m26598.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 42 0xcc5333ccc153ccc31306356e08e8dd1153b329eb252ac7b32d0b252ec4023507b34e0d6e4f58044f581c519d66519d6e53564b53578b5a064b5a0673622b0d629896705a4b74681486bc9686bd56872acd872add948cae988add9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m7644.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 43 0xc5a3a5ccc313ccc333ccc713cd832605589c0625680a333110e46a2ac7b02d5b213506b34e0d2e519d685a364a622a4d629884629894706a4d7291707291b07621a87621b0872ad894ec94988a5da11d26a34442a3444aa83d16a83d26ab40d8ab4198b8344ab910d8b910f0c0c693c1a321c45694c5a0e8c5a168ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m7644.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 29 0x8f533390e3a5929a66935d53a55d53a75173b06444b15d53b4619db72ca5c86302c8e78dc9e19dd1e19dd996562556b126b6b149ed2a4a3d2a6e01736e0b0b6ec173935a5cb46ca5b5019db50ca5d83656d880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m354486.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 45 0x51965651e78d535d535a08d65a365662288162289d62cb0b705173705a5c70619d729a5c76089d76219d76288186bca1872ca5875ca1875d5394eca59723a5988ae69a9a5c9a9ae6a11444a1146ea34d13a34d2aa8619da86d2aab4d13ab4d2ab8346eb9046ec0c302c19656c1a6b1c430eec45173c456b1c5a68dc5a6b1cc8173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m197022.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 44 0x35a6b14e0d134f4d2a51e78d535d535a36565a38d6622881629a5c62cb0b70517370619d706a5c76219d76288176289d86bca1875ca1875d5394eca59723a5988a66988ae69a9a5c9aba66a11444a1146ea32ca5a34d2aa830eea86d2aab4d13b91444b9146ec0c302c0c333c19656c430eec456b1c5a6b1cc5333ccc173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m178068.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 33 0xa34d02a830e6a83d0aa8618db830d6b830e6b83466b910e6b9145cc0c32ac19666c1966ec1a681c1a6a5c430e6c45153c5a6a5ccc153ccc32a0558a10a330a10e45429eb2a2ec55335079d4e0d7353565c5998e67468a586bcb197238d988aeecc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m203448.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 36 0x9a9ad69abad6a8618da861a5ab4d02ab4d0bb830e6b83466b90466b910e6b91466c1966ec1a681c430e6c4514bc5a6a5cc5153cc8153cc8313ccc313ccc32a0558a10a330a10e45429eb2a2ec55335079d4e0d7353565c5998e67468a586bcb197238d988aeeb83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m28488.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 37 0x94e39da11466a32c81a830e6a8618dab4d02ab4d0bb900e6b910e6b9145cb91466c0c313c1a6a5c430d6c430e6c4514bc5a681ccc153ccc32a0558a10a330a10e45429eb2a2ec55335069d35079d4e0d334e0d7353565c5998e67468a586bcb197238d988a6e988aeeb83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m184494.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 38 0x76218d76288d7628b1a8618da861a5ab4d02b830e6b83466b90466b910e6b9145cc0c313c0c32ac1a681c430d6c430e6c45153c456a1c5a6a5ccc1530558a10a330a10e45429eb2a2ec55335069d35079d4e0d334e0d7353565c5998e67468a586bcb197238d988a6e988aeeb83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m66396.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 39 0x9a9a44a11466a830e6ab4d02b83466b90466b910e6b9145cc19644c1966ec1a681c1a6a5c430d6c430e6c4514bc45153c456a1c5a6a5cc514bcc5153cc8313ccc153ccc313ccc32a0a330a10e45429eb2a2ec55335069d35079d4e0d334e0d7353565c7468a586bcb1988a6e988aeeb83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m27030.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 15 0x528a50a430b10945629baee2ed55335269d4e4d3353679d59b8e67408a586dd7397638d989a6eb80456cc030b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m13908.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 37 0x9abad6a83d0aab4d02ab4d0bb830d6b830e6b83466b910e6b9145cb91466c19644c1a681c430d6c4514bc456a1c5a6a5cc5153cc5313cc8153cc8313ccc153ccc313ccc32a0558a10a330a10e45429eb2a2ec55335079d4e0d3353565c5998e67468a586bcb197238d988aeecc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m26544.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 36 0x97239d972c819a9a44a11466a32c9da34d0ba830d6ab4d02ab4d0bb9145cc0c32ac1966ec1a681c1a6a5c4514bc456a1c5a681cc5153cc8313ccc153ccc32a0558a10a330a10e45429eb2a2ec55335079d4e0d7353565c5998e67468a586bcb197238d988aeeb83456cc530b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m196968.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 45 0xab4382cd5333cdd221d0e654d4678ad48696d5e38206356e08e8dd1153b329eb252ac7b32d0b252ec4023507b335a40135e4044e0d6e4f5801519d6e53578b5998045a0673622b0d629896705a4b7468147601b386bd56872add948cae972201988add9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m244956.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 46 0x9ab656b15d61b880eeb9946ebb1444c6b171c9e0eacc554bcd8326d19384d1e3a5d4e19dd5e38405589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62c893706a657291b07621b0872ad8948c9394ec94988a5da11d26a3244da83d21ab4198b8344ab910f0c0c693c19326c45694ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m244956.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 12 0x70665472965674678d76278d9ab8d6a83b0aab4b0bb91ae6c45ca1c5aca5cc5d53cccd53⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m10947.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01121.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m27084,[input0]⟩,⟨cubeModes.m13962,[input1]⟩,⟨cubeModes.m9588,[input2]⟩,⟨cubeModes.m9588,[input3]⟩,⟨cubeModes.m8130,[input4]⟩,⟨cubeModes.m197184,[input5]⟩,⟨cubeModes.m197184,[input6]⟩,⟨cubeModes.m79086,[input7]⟩,⟨cubeModes.m79086,[input8]⟩,⟨cubeModes.m39720,[input9]⟩,⟨cubeModes.m184062,[input10]⟩,⟨cubeModes.m184062,[input11]⟩,⟨cubeModes.m26598,[input12]⟩,⟨cubeModes.m26598,[input13]⟩,⟨cubeModes.m7644,[input14]⟩,⟨cubeModes.m7644,[input15]⟩,⟨cubeModes.m354486,[input16]⟩,⟨cubeModes.m197022,[input17]⟩,⟨cubeModes.m178068,[input18]⟩,⟨cubeModes.m203448,[input19]⟩,⟨cubeModes.m28488,[input20]⟩,⟨cubeModes.m184494,[input21]⟩,⟨cubeModes.m66396,[input22]⟩,⟨cubeModes.m27030,[input23]⟩,⟨cubeModes.m13908,[input24]⟩,⟨cubeModes.m26544,[input25]⟩,⟨cubeModes.m196968,[input26]⟩,⟨cubeModes.m244956,[input27]⟩,⟨cubeModes.m244956,[input28]⟩,⟨cubeModes.m10947,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span27084 : cubeModes.m27084.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span13962 : cubeModes.m13962.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span9588 : cubeModes.m9588.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span8130 : cubeModes.m8130.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span197184 : cubeModes.m197184.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span79086 : cubeModes.m79086.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span39720 : cubeModes.m39720.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span184062 : cubeModes.m184062.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span26598 : cubeModes.m26598.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span7644 : cubeModes.m7644.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span354486 : cubeModes.m354486.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span197022 : cubeModes.m197022.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span178068 : cubeModes.m178068.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span203448 : cubeModes.m203448.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span28488 : cubeModes.m28488.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span184494 : cubeModes.m184494.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span66396 : cubeModes.m66396.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span27030 : cubeModes.m27030.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span13908 : cubeModes.m13908.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span26544 : cubeModes.m26544.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span196968 : cubeModes.m196968.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span244956 : cubeModes.m244956.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span10947 : cubeModes.m10947.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows20
