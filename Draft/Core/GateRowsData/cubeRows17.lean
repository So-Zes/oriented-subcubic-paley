module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows17

def input0 : Chunk := ⟨0,
      wordBlock 24 46 0x51e65451e78d5a06565a08d65a3656629a5c62cb0b705173705a5c729a5c74689d76089d76219d76288186bae6872ca5875d53948ca594e3a5972ca5988a66988ae69a9a669a9ae6a11444a1146ea32ca5a34d2aa830eea8619da86d2aab4d2ab8346eb900eeb9046eb91444c19656c1a6b1c430eec45173c456b1c5a6b1cc5333cc8173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m22764.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 50 0x35078d535d535998d65a06565a08d65a38d662cb0b705173706a5c729a5c74689d76089d76219d76288176289d86bae6872ca5875ca1875d5394e3a594eca59723a5988a66988ae69a9a5c9aba66a1146ea32ca5a34d13a34d2aa830eea8619da86d2aab4d2ab830eeb900eeb91444b9146ec19656c1a68dc430eec436b1c45173c5a6b1cc5173cc5333cc8173ccc173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m9642.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 26 0x5a3ca16290ee760a66760ae686ba6687533394eb0a9abd2aa34173a86444ab4173b90d13b90d53c1a19dc43302c5a19dcc868dcc878d06346e08e89d1153332d0ae6706b0a875a5c948d53cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m178770.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 27 0x4f56b15a3ca16290ee760a66760ae686ba6694eb0a9883a59abd2aa34173b90d13b90d53c1a19dc43302c5a19dcc868dcc878d1153332ab6b15a078d706b0a760173875a5c948d53a86ca5c45654cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m60672.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 28 0x2d565435ea5c4f56b15a0ca55a3ca16290ee7058817290ee760ae686ba66948b0b94eb0a9abd2aa34173a86444ab4173c1a19dcc868dcc878d06346e2ab6b12d0ae651ed2a706b0a760173a83ca1b9019dc45654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m21306.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 28 0x29e68d35ea5c4f56b1535d135a3ca16290ee705881760ae686ba6687533394eb0a988b0b9abd2aa34173c1a19dcc868d06346e1153332ab6b12d0ae651ed2a5a078d760173948d53a86ca5b9019dc43656cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m8184.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 28 0x90e3a5929a66a55d53ad5d53af5173b06444b35173b4619db72ca5c86302c8e78dd0e78dd1e19dd4e78dd5e19dd830ee2556b126b6b149ed2a4a3d2a6c5b0b6e0b0b6ec173935a5cb46ca5b5019dd83656d880ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m354702.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 40 0x6388108e3021154442ecb0b35078d35e78d4e0d534f4d2a4f5d5351e78d5356545998d65a365662289d629a5c62cb0b705173706a5c729a6676219d86bae6875d5394e3a5972ca5988a669a9a5ca1146ea34d2aa8619da86d2ab8346eb910eec0c333c19656c1a68dc1a6b1c430eec5a6b1cc5333ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m236604.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 42 0x4e0d535a365662288162289d705173705a5c729a5c74689d76019d76219d76288176289d875d5394e3a59723a5972ca5988a66988ae69a9a5c9a9ae69abae6a11444a1146ea34d13a34d2aa8619da86d2aab4d2ab8346eb900eeb9146ec19656c1a6b1c430eec436b1c456b1c5a68dc5a6b1cc5333cc8173cc8333ccc302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m197238.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 45 0x35078d4e0d5351e78d535d535998d65a08d65a365662288162cb0b705173706a5c729a5c74689d76019d76288176289d86bae6875ca1875d53948ca594e3a5972ca5988ae69a9a5ca1146ea32ca5a830eea8619da86d2aab4d13ab4d2ab8346eb900eeb9046eb91444c0c302c19656c1a6b1c430eec456b1c5a68dcc5333cc8173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m79140.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 23 0x29a78d534d53869ae6975ca1a95d13c4e68d3556b14e3d2a620b0b72c17398ea5ca10ca5ab219dc08656c590ee0518d60a23a510c54b745881a10d13b86444c0868dcc3302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m39774.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 48 0x35e78d4f4d534f5d1351e78d5998d65a08d65a365662288162cb0b705173705a5c70619d729a5c76089d76219d76288186bae6875d539483a594eca59723a5972ca5988a669a9ae69abae6a11444a32ca5a34d13a34d2aa830eea8619da86d2aab4d2ab8346eb9046eb910eeb9146ec0c302c0c333c19656c430eec5a6b1cc5173cc5333cc8173ccc173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m184116.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 46 0x2d5b0b4f4d5351e78d5a08d65a365662cb0b705a5c74689d76019d76089d76219d76288186bae6875ca1875d539483a5948ca594eca59723a5972ca5988ae69a9a5c9abae6a11444a1146ea34d2aa83d2aa8619da86d2aab4d2ab900eeb91444b9146ec0c302c0c333c19656c1a6b1c430eec436b1c45173c5a68dc5a6b1cc5173cc5333cc8333ccc173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m26652.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 46 0x51e78d5a36565a38d6622881629a5c62cb0b705173706a5c74689d76019d76089d76288186bca1875d5394eca59723a5972ca5988a66988ae69a9a5c9a9ae6a11444a32ca5a34d2aa830eea83d2aa8619da86d2aab4d13ab4d2ab8346eb9046eb910eeb91444c0c302c19656c1a6b1c430eec436b1c45173c456b1cc5333cc8173cc8333ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m22278.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 41 0x2ec54b35078d4e0d134e0d534f5d5351e65451e78d5998d662289d629a5c70517370619d706a5c76219d76288176289d86bae6875d539723a5972ca5988a66988ae69a9a5ca11444a1146ea34d2aa830eea8619dab4d2ab8346eb910eec0c302c0c333c1a6b1c430eec45173c456b1c5a68dc5a6b1ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m178284.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 43 0x2d554b2ec54b35068d4e0d534f4d2a51e78d535654535d535998d65a36565a38d662288162289d629a5c62cb0b705173729a6674619d74689d76219d86bae686bca1875ca1875d5394e3a594eca59723a5988a66988ae69a9a5ca34d2aa86d2ab8346eb910eeb91444c0c333c19656c1a6b1c430eec5a6b1cc5333ccc173ccc302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m60186.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 43 0x2ec54b4e0d53535d535998d65a08d65a365662289d629a5c706a5c729a5c74689d76089d76219d76288176289d86bae6872ca59483a5948ca59723a5988a66988ae6a34d13a34d2aa83d2aa8619dab4d13ab4d2ab8346eb910eeb91444b9146ec19656c1a68dc1a6b1c430eec45173c456b1c5a68dcc5333cc8173ccc302ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m20820.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 48 0x2d0b0b2d5b0b2ec54b4e0d5351e78d535d535a06565a08d65a365662289d62cb0b706a5c729a5c74689d76019d76089d76288186bae686bca1875ca1948ca594e3a59723a5972ca5988a66988ae69a9a5c9a9ae6a1146ea34d13a83d2aa8619dab4d2ab8346eb900eeb91444b9146ec0c302c19656c1a68dc1a6b1c430eec436b1c45173c5a6b1cc8173cc8333ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m7698.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 25 0x94ea8d94eda59882669ab2669abceea34133ab4133b90c56c1905cc1a09dc43281cc870bcc874b06248d08c91335a4814f490262c913705b4b875b4b9a9244a32481a86da5c19244c436d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m20334.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 50 0xb0554bb151b3c556b1c636b1cda201cdd221cec333d063a5d0e1aad1e1aad1e3a5d4678dd5e3a506356e08e8dd1153b329eb252ac7932ac7b32d0b1d2ec40235a40135e42a4f48024f581c519d66519d6e53578b5998045a064b5a0673622b0d629896705a4b74681486bd56872acd872add948cae9ab2029ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m262470.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 52 0x8f5301b1519cbb244dbb5444c636b1cc5313cc8316cdc302cec302d0e19dd1e3a5d4e794d5a1a8d5e3a505589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e519d685a064d622a4d62988462989462c893706a657291b07468947621a87621b0872ad8948c93988a5da11d26a3244da34442a3444aa83d16ab4198b8344ab910f0c19326c4568bcc5321ccc158ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m262470.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 21 0x2526b125bae626d6b149bd2a4a4d2a4b678d6c0b0b6e41736e4b0b6ed173909a5c92dd53936a5cb40ca5b5219db52ca5b7619dd80656d890eed89656d9b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m367446.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 39 0x875d4b94ec9d98846e9ab6569b1a5c9b5a5ca11466a15ca1a32c81a32c9da35444a838d6a85d13a863a5a86d0aa9019da9619dab4d02ab4d0bb830e6b900e6b910e6b9145cbb5444c0c32ac0e654c19644c1966ec19a66c1c302c1e302c4268dc4514bc480eec4b0eec5a681cc5b0bccc313cde302⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m28461.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 49 0xb0554bb151b3b830e6c4668dc4b16ec4d15ccc5154cdc302cde325d063a5d0e1aad0e654d4678dd5e1aa06356e08e8dd1153b329eb252ac7932ac7b32d0b1d2d0b252ec40235a40135e40435e42a4e0d6e4f48024f581c519d66599804622b0d629896705a4b7468147601b3872acd872add948c96948cae988add9a92049ab231a11ca6a3444ba86d25b900ddc0c653c1a325⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m205608.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 48 0x98846eb1519cbb20d8bb244dbb5444c5e0eac9e0eacd9168cdc302cde302d05794d0e19dd0e794d19384d4819dd4e79405589c06256808c8d80a333110e46a1113b02ac7b02d0b262d5b213506b34e0d2e5a064d622a4d629884706a4d706a657291b07621b0872ad894ec94988a5da34442a83d16a83d26ab4198b8344ab910d8c0c693c19326c1a301c4568bccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m205608.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 46 0xba30f1bb4402c620f1c6268dc6b0f1cc5b0bcda201cdd20406356e08e8dd1153b329eb252ac7932ac7b32d0b252ec4023507b335a40135e40435e42a4f581c519d66519d6e5a0673622b0d629896705a4b7468147601b386bd56872add948cae972201988add9a92049ab231a11ca6a3444ba86d25b8340ab900ddc0c653c1a325c43696cc5221cc816e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m87510.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 53 0xab4d0bbb10d8bb20d8bb3442bb5444c5a6a5c6b6b1cc8316cc832ecd5173cde302ce0173cec30205589c08c8d80a333110e46a2ac7b02d0b262d5b213506b34e0d2e519d685a064d5a364a622a4d62988462c893706a4d706a657291b07468947621a87621b0872ad8948c9394ec94988a5da11d26a3244da34442a3444aa83d16a83d26ab4198b8344ab910d8c0c693c19326c1a321c45694cc5321ccc168⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m87510.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 39 0xc5a681cdc30298ea54c59ae604e89d05089d06054b0953330a03331103a512046e12346e290ae6299ae652278d603a66623b0a62b881703a6676b881848d5384cd53a05d13a35444bb5444c05654c0668dc1e302c4668dcde3023556b14e3d2a620b0b72c17398ea5ca10ca5ab219dc08656c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m48144.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 38 0x989ad6b36444b80656b808d6c09a5cc9b302cc054bcc0b0bd403a508b8d612554b52678d604b0b62a881701a6672517384dd53a02ca5a31444a84d13a9619dbb1444c0165605289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m192486.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 35 0xb80656b808d6c5b881cc054bcc0b0b06554b08b8d61163a552678d604b0b62a881701a66725173a02ca5a84d13bb1444c01656c1c302c4268dc4b0ee05289d0a433310946e29bae63526b14e4d2a53678d624b0b72d17386dd53989a5ca12ca5ab619dc09656c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m35022.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m22764,[input0]⟩,⟨cubeModes.m9642,[input1]⟩,⟨cubeModes.m178770,[input2]⟩,⟨cubeModes.m60672,[input3]⟩,⟨cubeModes.m21306,[input4]⟩,⟨cubeModes.m8184,[input5]⟩,⟨cubeModes.m354702,[input6]⟩,⟨cubeModes.m236604,[input7]⟩,⟨cubeModes.m197238,[input8]⟩,⟨cubeModes.m79140,[input9]⟩,⟨cubeModes.m39774,[input10]⟩,⟨cubeModes.m184116,[input11]⟩,⟨cubeModes.m26652,[input12]⟩,⟨cubeModes.m22278,[input13]⟩,⟨cubeModes.m178284,[input14]⟩,⟨cubeModes.m60186,[input15]⟩,⟨cubeModes.m20820,[input16]⟩,⟨cubeModes.m7698,[input17]⟩,⟨cubeModes.m20334,[input18]⟩,⟨cubeModes.m262470,[input19]⟩,⟨cubeModes.m262470,[input20]⟩,⟨cubeModes.m367446,[input21]⟩,⟨cubeModes.m28461,[input22]⟩,⟨cubeModes.m205608,[input23]⟩,⟨cubeModes.m205608,[input24]⟩,⟨cubeModes.m87510,[input25]⟩,⟨cubeModes.m87510,[input26]⟩,⟨cubeModes.m48144,[input27]⟩,⟨cubeModes.m192486,[input28]⟩,⟨cubeModes.m35022,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span22764 : cubeModes.m22764.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span9642 : cubeModes.m9642.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span178770 : cubeModes.m178770.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span60672 : cubeModes.m60672.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span21306 : cubeModes.m21306.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span8184 : cubeModes.m8184.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span354702 : cubeModes.m354702.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span236604 : cubeModes.m236604.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span197238 : cubeModes.m197238.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span79140 : cubeModes.m79140.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span39774 : cubeModes.m39774.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span184116 : cubeModes.m184116.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span26652 : cubeModes.m26652.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span22278 : cubeModes.m22278.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span178284 : cubeModes.m178284.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span60186 : cubeModes.m60186.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span20820 : cubeModes.m20820.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span7698 : cubeModes.m7698.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span20334 : cubeModes.m20334.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span262470 : cubeModes.m262470.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span367446 : cubeModes.m367446.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span28461 : cubeModes.m28461.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span205608 : cubeModes.m205608.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span87510 : cubeModes.m87510.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span48144 : cubeModes.m48144.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span192486 : cubeModes.m192486.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span35022 : cubeModes.m35022.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows17
