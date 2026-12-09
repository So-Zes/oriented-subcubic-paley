module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix01211
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows16

def input0 : Chunk := ⟨0,
      wordBlock 24 35 0x72da5cab6d2ab800eec5b6b1cc017312554b293ae636a6b14dcd2a52678d604b0b701a6672517384dd539b1a5ca84d13a9619dbb1444c4268dc4b0ee05289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m15636.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 49 0xb151b3b91c66b91d66c45793c55173cc5713ccc713cd515ccec173cec333d1e1aad1e3a5d4e1aad5e3a506356e08e8dd1153b329eae529eb252ac7932d0b1d2ec4023507b335e42a4e0d6e4f5804519d6e53564b53578b5a0673622b0d6298967468147601b386bc9686bd56872add948cae988add9ab231a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m237252.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 52 0x9aba669abae6af5541b1519cb83ca1b880eec2c670c4574bc45794c636b1c8e794c9e0eac9e384cc5361cc568bcc5694ccc693d0e19dd4679405589c06256808c8d80a33311113b02ac7b03506b34e0d2e519d685a364a622a4d62988462c893706a657468947621a8872ad894ec94988a5da11d26a34442a83d16ab40d8ab4198b8344ab910f0c0c693c1a301c4568bc5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m237252.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 40 0x4ccd535888d65ab65671517374e19d75019d77289d950ca595e3a5991a5c991ae6999ae6a8cd13a8e19daa30eeb880eeb8846eb990eeba30eeba346ec29656c556b1c630eece0173ce03330438d60838d60863a510554b619a6661a881719a66a29444a2cd13aacd13ba9444c3268dc34302c7268dcf4302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m119154.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 49 0xb830eeb8346eb91444ba30f1c4816ec5a6b1c620f1cc5333ccc173ccc302ccc333cd515cce0233ce0333cec173cec202cec33306356e08e8dd1153b329eae52ac7b32d0b1d2ec4024e0d6e4f4802519d6e53578b5998045a064b622b0d6298967468147601b386bc96872add948cae972201988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m79788.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 52 0xa83d61ab519cb834cab83d61ba30eec0c0d8c2c302c2c670c45794c630eec636b1c6b6b1ccc693cd0173cd5173cd9168cda32105589c08c8d80a333110e46a1113b02ac7b02d0b263506b34e0d2e519d685a064d5a364a622a4d62989462c893706a4d7291707468947621b0872ad8948c93988a5da11d26a3444aa83d26ab40d8ab4198b8344ab910f0c0c693c45694c5a168cc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m79788.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 47 0xb0554bb151b3b91444c45793c4d15ccc5754d063a5d0e19dd48793d5e1aad5e38206356e08e8dd1153b329eae529eb252ac7932d0b252ec4023507b335a40135e40435e42a4e0d6e4f581c519d6653564b53578b5a0673622b0d629896705a4b74681486bc9686bd56872acd988add9a92049ab231a11ca6a3444ba86d25b900ddc0c653c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m184764.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 48 0xcc8173cc8716cd8326cdc168cdc302d0e19dd19168d4678dd4e794d5e38405589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a364a622a4d62988462c893706a657291707291b07468947621a8872ad894ec94988a5da11d26a3244da34442a83d16a83d26ab4198b8344ab910f0c0c693c19326c1a301c4568bc5a0e8cc5321⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m184764.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 43 0xc636b106356e08e8dd1153b329eae529eb252ac7932ac7b32d0b1d2d0b252ec4023507b335e42a4e0d6e4f581c519d66519d6e53564b53578b5998045a064b5a0673622b0d629896705a4b7468147601b386bc9686bd56872acd948c96948cae988add9a9204a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m66666.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 51 0xb90ca5ba30eec19384c6b6b1cc574bcc5794ccc333ccc713cd0173cd5173cdd321ce0173cec30205589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a364a622a4d629884706a4d7291707291b07468947621a87621b0872ad894ec94988a5da11d26a34442a3444aa83d16a83d26ab40d8ab4198b8344ab910f0c1a321c45694c5a0e8c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m66666.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 48 0xc452a1c5a2c1cc5333cc570bcc574bcc5754ccc12accc173ccc302ccd15ccdc30206356e08e8dd1153b329eb252ac7932ac7b32ec40235a40135e42a4e0d6e4f58044f581c519d6653564b53578b5a064b622b0d629896705a4b7468147601b3872acd872add972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m27300.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 45 0xbb044dbb5444c5a2a5c5a3a5c5e0eacc5361cc568bcc574bcc8753cda321cdc30205589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a364a622a4d62989462c893706a4d706a657291b07468947621a8872ad8948c93988a5da11d26a3244da34442a83d26ab40d8b910d8b910f0c19326c45694cc5321ccc158⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m27300.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 37 0x72da5cab6d2ac090eec5b281c5b302cc0173cc074bcc0753cc078d0943330963a5601a66604b0b72517376a8819b1a5ca02ca5a04d13c01656c0268dc4b0eecdc30205289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m14178.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 40 0xccc302ccc33306356e08e8dd1153b329eb252ac7932d0b252ec4023507b335e42a4e0d6e4f581c519d6653564b53578b5998045a064b5a0673622b0d629896705a4b7468147601b386bc9686bd56872acd872add972201988add9ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m9804.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 47 0xc5a881cc8753ccc302cd8326cdc30205589c06256808c8d80a333110e46a1113b02ac7b02d5b213506b34e0d2e519d685a064d622a4d62988462989462c893706a4d706a657291b07621a8872ad8948c9394ec94988a5da11d26a34442a3444aa83d16a83d26ab40d8ab4198b8344ab910d8b910f0c0c693c19326c4568bc45694c5a0e8c5a168cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m9804.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 34 0x86b2b1948b9d94ea9d94eb9d972a9d988ceea3209da8650aab450bb83ce6b9105cb91ce6c0c12ac1906ec452a1c5a2a5cc5713ccc12accc75306248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a32481a86da5c19244c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m79302.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 35 0x706854762b8d872a9d94eb9d988c6e988cee9abc569abcd6a3450ba8658dab4502b90ce6b9105cc0c12ac1906ec1a2a5c432a1c432e6c4574bcc8753ccc12a06248d1112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a32481a86da5c19244⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m184278.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 34 0x7058547059537620b186b2b194eb9d972a9d988c6e988ceea3209da8650ab90ce6b9105cb91c66c1906ec432e6c5a2a5cc5753cc8753ccc12a06248d08c9131112662ab6d635a4814f490251eda562c913705b4b875b4b9a9244a3248da86da5c19266c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m66180.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 39 0x746aa594ea9d94eb9d972a9d972b8d972b9d9a9cd69abcd6a1105ca8658dab450bb83c56b83cd6b90c66b90ce6b9105cc0c12ac432a1c432e6c45753c5a281cc570bcc8753ccc12a06248d08c9131112662ab6d635a4814f490251eda562c90262c913705b4b875b4b9a9244a32481a86da5c19244⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m26814.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 23 0x2ab6d63526b135a4814e4d2a4f490251eda553678d624b0b62c902705b4b72d17386dd53875b4b989a5c9a9244a32481a3248da86da5ab619dc09656c19244c436d6c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m13692.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 26 0x8b43338f5333a75173ad5d53b15d53c86302c8e78dd0e78dd1e19dd5a19dd9965626b6b14a3d2a6c5b0b6e01736e0b0b6ec17390ea5c935a5cb46ca5b5019db50ca5b7219dd83656d880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m374142.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 42 0x4f4d534f5d5351e65451e78d5a08d65a365662288162289d629a5c70517370619d729a6676019d76288176289d872ca5875d53948ca59723a5988ae69a9a5c9a9ae6a11444a1146ea34d2aa830eea8619da86d2aab4d2ab830eeb9046eb91444c0c302c19656c1a6b1c430eec436b1c45173c5a6b1cc8173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m199182.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 28 0x51e44453554b59946e5a046e5a346e62268d62965670565470678d74678d76078d7626b186b8d687289d87588194889d9888d6a11a66a34b0ba83b0aab4b0bb91a5cc0cd13c0cd2ac1aca5c43ca1cc8d53cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m24222.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 25 0x94eca5972ca5988a669a9a5c9abae6a11444a32ca5a34d2aa830eea8619da86d2aab4d2ab910eeb91444b9146ec0c302c1a6b1c430eec45173c456b1c5a68dc5a6b1ccc173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m178041.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01211.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 29 0x935d53ad5d53b06444b15d53b35173b4619db72ca5c86302c8e78dc9e19dd0e78dd1e19dd4e78d2556b126b6b149ed2a4a3d2a6c5b0b6e01736e0b0b90ea5c935a5cb46ca5b5019db50ca5b7219dd83656d880eed88656⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m355188.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 43 0x35078d35e68d4e0d534f4d2a51e65451e78d5998d65a38d662288162289d629a6662cb0b70517370619d729a5c729a6676288176289d86bae6875ca1875d5394e3a59723a5988ae69a9a5c9aba66a11444a1146ea32ca5a34d13a830eea8619dab4d13ab4d2ab8346eb91444c0c302c0c333c1a6b1c430eec5a6b1cc5173ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m237090.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 45 0x5a38d662289d629a5c70517370619d729a5c74619d76089d76288176289d86bae6872ca5875ca1948ca594e3a59723a5988a669a9a5c9a9ae69aba66a11444a1146ea32ca5a34d2aa830eea83d2aa8619dab4d2ab830eeb8346eb9046eb910eeb91444c0c302c1a6b1c430eec436b1c45173c5a68dc5a6b1cc5173cc8173cc8333ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m197724.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 46 0x51e65451e78d5998d65a08d65a36565a38d662289d70517370619d729a5c729a6676019d76089d76288176289d86bae6875ca1875d53948ca59723a5972ca5988a669a9a5ca1146ea34d13a34d2aa830eea8619da86d2aab4d2ab9046eb910eeb91444c0c302c19656c1a6b1c430eec436b1c45173c5a68dc5a6b1cc5333cc8173cc8333ccc173ccc302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m184602.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 43 0x35078d4e0d534f5d1351e65451e78d5996565a365662289d629a5c62cb0b70517370619d729a5c76288176289d86bca1875ca194eca59723a5988ae69a9a5ca11444a1146ea32ca5a34d13a34d2aa830eea8619dab4d2ab910eeb91444c0c302c19656c1a68dc1a6b1c430eec45173c456b1c5a6b1cc5173cc5333ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m180228.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 45 0x2abae62d554b2ec54b2ecb0b35078d4f4d2a51e78d5356545996565998d65a36565a38d662289d629a6662cb0b705173706a5c729a5c74619d76288176289d86bca1875ca1875d5394e3a594eca59723a5972ca59a9a5ca11444a1146ea34d13a34d2aa830eea8619da86d2aab4d2ab910eec0c302c0c333c1a6b1c430eec5a68dcc5333ccc173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m62130.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m15636,[input0]⟩,⟨cubeModes.m237252,[input1]⟩,⟨cubeModes.m237252,[input2]⟩,⟨cubeModes.m119154,[input3]⟩,⟨cubeModes.m79788,[input4]⟩,⟨cubeModes.m79788,[input5]⟩,⟨cubeModes.m184764,[input6]⟩,⟨cubeModes.m184764,[input7]⟩,⟨cubeModes.m66666,[input8]⟩,⟨cubeModes.m66666,[input9]⟩,⟨cubeModes.m27300,[input10]⟩,⟨cubeModes.m27300,[input11]⟩,⟨cubeModes.m14178,[input12]⟩,⟨cubeModes.m9804,[input13]⟩,⟨cubeModes.m9804,[input14]⟩,⟨cubeModes.m79302,[input15]⟩,⟨cubeModes.m184278,[input16]⟩,⟨cubeModes.m66180,[input17]⟩,⟨cubeModes.m26814,[input18]⟩,⟨cubeModes.m13692,[input19]⟩,⟨cubeModes.m374142,[input20]⟩,⟨cubeModes.m199182,[input21]⟩,⟨cubeModes.m24222,[input22]⟩,⟨cubeModes.m178041,[input23]⟩,⟨cubeModes.m355188,[input24]⟩,⟨cubeModes.m237090,[input25]⟩,⟨cubeModes.m197724,[input26]⟩,⟨cubeModes.m184602,[input27]⟩,⟨cubeModes.m180228,[input28]⟩,⟨cubeModes.m62130,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span15636 : cubeModes.m15636.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span237252 : cubeModes.m237252.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span119154 : cubeModes.m119154.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span79788 : cubeModes.m79788.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span184764 : cubeModes.m184764.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span66666 : cubeModes.m66666.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span27300 : cubeModes.m27300.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span14178 : cubeModes.m14178.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span9804 : cubeModes.m9804.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span79302 : cubeModes.m79302.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span184278 : cubeModes.m184278.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span66180 : cubeModes.m66180.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span26814 : cubeModes.m26814.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span13692 : cubeModes.m13692.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span374142 : cubeModes.m374142.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span199182 : cubeModes.m199182.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span24222 : cubeModes.m24222.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span178041 : cubeModes.m178041.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span355188 : cubeModes.m355188.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span237090 : cubeModes.m237090.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span197724 : cubeModes.m197724.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span184602 : cubeModes.m184602.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span180228 : cubeModes.m180228.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span62130 : cubeModes.m62130.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows16
