module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows40

def input0 : Chunk := ⟨0,
      wordBlock 24 60 0xab454bab478ab83d61b90173b90235b90ca5b9145eb9181eb91ca0ba040bba30eeba30f2ba346ec1a3a5c436a1c438d6c45154c62171c63171c6b0f2c6b6b1cc5654cc819dcc881eccc22bccc32bcccb18cd0225cd5333ce0233ce0333cec173cec3330558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9988a5ea11ca0a11d20a32448a34448b900dec0c650c19320c1a320 ++
      wordBlock 24 3 0x9abad6a86d0aa8ed2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m62002.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 60 0xa9ed2aaa30f1ab4d1ab900f1b9081db91226b9145cb9946eba040dba042eba30eec4378ac45ae1c5a205c5a685c5a6a1c6268dc630f1cc5153cc8169cc821dcc842eccc153ccc169ccc1aaccc31accc32accc813cd0226cd0333ce0173ce023306256906356908c8da08e8da1113b41153b429eb222ec40335a40535e4054f580353564c5998065998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac45691c5a169 ++
      wordBlock 24 4 0x999ae69a9d549abd51a86d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m62002.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 59 0x98846e988d2ba32c9da86d0aab4d0bab4d18ab519cb838d6b83d61b90233b90ca5b9145ebb440bc190eec1966ec436a1c438d6c43ae1c45794c4816bc5a3a5c5a6a8cc540bcc5794cc819dcc821dcc8656cc881eccc318ccc32accc650ccc690cce15c0558d90a33b210e46c2ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a4862989062c8907601b57621b5872ad9875ad9988a5e988adea11d20a32448b910dec0c650c0c690c19320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m22636.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 60 0xa32c81b830e6b83d22b90466b9081db91226b9145cb91474b950f1bb240dbb4403c19384c19644c1966ec19a66c1a0e9c1a6a9c4668dc4e15cc5a6a9c5a8c1cc5153cc5322cc554ccc5794cc5813cc819dcc8313ccc32acccb1acde20506256906356908c8da08e8da1113b41153b429eae229eb222ec54335e4054f48034f580353564c53578c5998c6706a4c72917486bc9186bd519723859a92069ab206a83d22ab40daab419ac43691c45691c5a0e9c5a169 ++
      wordBlock 24 3 0x96c2339ac233a32881⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m22636.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 56 0x97239da3454ba863a5a960f2ab4d0bb90435b9145eb9181ebb1448bb30dec01654c0c32bc1a3a5c1a6a5c436a1c438d6c45794c4b0eec5a161c5a225c5aae1cc5654cc5b0bcc832bcc8816ccc32acdd16bcdd16c0558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5ea11d20a32448b900dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m9514.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 58 0xa9619db83226b83ca1b91474b930dabb040dbb30dabb3406c1a6a1c1a6a9c4378ac458d1c45ae1c4b0eec4d169c5a685cc5153cc5161cc842eccc169ccc19accc31accc32accc813cd8226cd8303cdc322cdd30306256906356908c8da08e8da1113b41153b429eb222ec4032ec54335e4054f48034f580353578c5998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab40dac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m9514.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 38 0xc2c23305523306342e08e81d0a342e10e81d1152332d56b15a3d2a6220f1746aca94ea5ca1115ca3219db83d61c0c1aac190eec45794cc5794ccc1aa06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173762171875a5c94ed54a83ca1b9019db9119cc45654cc80eeccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m60544.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 43 0x57281d57289d683ae1686aca6a3b0a7a3aca7ab0f180cd2a834b0a88cd2a8ac3338b4aca8ccd2a8ec333a43d61a55ca1ad5d61af515cb1119cb15d61c8c0eac8e19dc8e794d05794d0e19cd0e654d4e7942556b1255ae125aae126b6b149ed2a4a3d2a4b478a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m354574.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 60 0x9ab2169abad69abc569abcd6af5159af515caf540bb83c56b90433b9145eb9946cba00eeba040bba30eeba30f1ba346ec5a6a5c6b171cc570bcc832bcd0225cd515ccd5333ce0235cec333d05654d0e794d1e3a5d46225d4e1aad5e1aad5e1ac0558d90a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900dec0c690c19320c1a320ccc16b ++
      wordBlock 24 1 0x9a9cd6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m236476.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 60 0xb900f1b9105cb91c66b99444b9946eba30eeba342eba346ec45754c8e19dc9e385cc5753cc821dccc12accc169ccc31accc613ccc713cd5174cd5333cec302d0e15cd463a2d4668dd4e19dd4e1aad4e794d5e3a206256906356908c8da08e8da1113b41153b429eae22ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac43691c45691c5a0e9c5a169 ++
      wordBlock 24 2 0x999a66ad5173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m236476.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0xb3554bb83c56b83ce1b9005eb900f2b90c25b9105eb91460bb440bbb540bc1a6a5c4c16bc5a16cc5a361c5a6a5c5a6a8c5e0eac9e0eac9e1aac9e3a5cc560bcc5754cc8159ccc12bccc310ccc32acda225cde225d05794d1e3a5d4678ad5e1acd5e2250558d90a33320a33b210e46c2ac7b23506b54e0d2b4e0d6b519d6c622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c650c0c690c1a320cc816bccc16b ++
      wordBlock 24 3 0xab458ab15173b3519c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m197110.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 60 0xb15173b15d61b830e6b834cab900dab9105cb910e6b91474bb240dc1e322c4c0eac4e15cc5a361c833a2c8678dc8c1aac8e19dcc5313cc5713cc8153cc8169ccc12accc153ccc31acda169d0678dd0e654d4668dd4819dd4e794d5e1aad5e3a206256906356908c8da08e8da1113b41153b429eae22ec4032ec54335a40535e4054f48034f580353564c5998065998c6706a4c72917486bc919723859a92069ab206a83d22ab40daab419ac45691c5a0e9c5a169 ++
      wordBlock 24 1 0xa950f1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m197110.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 60 0xab44caab450aab450bab4d0bab50d9ab519cb9005eb90c25ba00eeba040bba046eba30f1bb20d9bb50d9c436a1c4816bc5515cc5a6a5c62171c626b1cc560bcc570bcc5754cc821dcc832bccc12bccc32acd0333cd5171cd916ccda225cde16ccde225cec332cec3330558990558d90a33b210e46c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622b0862c8907601b57621b5872ad9988a5e988adea11ca0a11d20a32448b900deb910dec0c650cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m79012.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 60 0xba00eeba046eba30eeba30f1ba346ebb240dc0e654c1a6a1c1e322c2268dc2c333c432e6c45153c452e1c4e15cc55173c55174c5a685c630eecc5161cc5361cc8153cc8169cc8713cc8753ccc31accc613cd0226cd515cce0173ce0233cec30206256906356908c8da1113b41153b429eae229eb222ec4032ec54335e4054f48034f580353578c5998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169 ++
      wordBlock 24 2 0xb91474b950f1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m79012.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0xb15173b1519cb3554bb830e1b83c16b83c56b83ce1b9145eb91470bb30dec1a6a5c5a6a8c5d16bc8678ac9e0eac9e1acc9e3a5cc570bccc22bccc318ccd16ccdd16bd05794d0e16cd0e19dd46225d4678ad4819dd4e1aad5e1aa0a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900deb910dec0c650c19320c1a320cc816bccc16b ++
      wordBlock 24 1 0xab4d0b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m183988.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 57 0xb830e2b900f1b90433b9105cb91466b91474bb040dbb3446c0268dc45154c8e19dc8e1aacc514ccc5153cc5713cc821dccc12accc31accc753cd8226cd8303d063a2d463a2d4678dd46794d4819dd5e20506256906356908c8da08e8da1113b41153b429eae22ec54335a40535e4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc919722059723859ab206a83d22a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m183988.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 57 0xab44caab4d0bab519cb83c56b83ce1b900f2b90233b9081db908deb9145ebb440bbb540bc1966ec19b20c436a1c438d6c4574bc5a2a5c5a2e1c5a361c5a6a5c5aae1cc5161cc560bcc5754cc8159cc8216cc821ecc832bcc8816ccc42bcd9320cde2250558d90a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622b0862989062c8907601b57621b5872ad9988a5ea11ca0a11d20a32448b910dec0c650cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m22150.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 58 0xab48dab830e6b838d1b83ce6b900dab9081db90c66b9105cb91226b91474bb5403c1906ec19a66c1a0a9c1a6a9c430cac452e1c5a685cc5154cc5161cc5226cc554ccc5613cc5753cc5813cc821dcc8313cc8613cccb1acce15ccde20506256906356908c8da08e8da1113b41153b429eae235a40535e4054f48034f580353564c5998c6706a4c7291747291b486bc9186bd519723859a92069ab206a83d22ab40daab419ac43691c45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m22150.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 53 0xab40d9ab4118ab419dab450aab4d0bb83c56b90ca5ba040bba30f2ba346ec2c6b0c43361c436a1c45154c630eec63171c6b0f1c6b0f2cc570bcc8656ccc1aacd0225cd5173cd5233cd5333ce0235cec3330558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c622a48622b086298907621b5872ad9988a5e988adea11ca0a11d20a32448b900dec0c650c0c690cc816b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m60058.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 60 0xa34d1aa8e19db91174ba040dba046eba30eeba30f1ba346ec2268dc226b1c430cac452e1c45794c5a6a9c6268dc630eec630f1c63171c6b171cc5226cc5361cc5753cc5754cc578ccc815ccc821dcc8713ccc169ccc1aaccc32acd0333cd515ccd5233ce0173ce023306256908c8da1113b41153b429eae22ec4032ec54335a40535e4054f480353564c53578c5998065998c6706a4c86bc9186bd519722059723859ab206a83d22ab40dac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m60058.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 40 0x57289d686b0a783aca7a30ee834b0a88cd2a8ac3338ccd2a8ec333a43d61a55173ac5d61b15173b15d61c86794c8c1aac8e19dc8e794d05794d06794d1e1aad46794d4e7942556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m354412.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 60 0xb900f2b9040bb9046eb9145cb950f1bb440bc436a1c4514bc5a171c5a6a5c5e0eac8c1aac9e1aac9e1acc9e3a5cc515ccc516ccc5333cc8159cc8216ccc320ccc32acce15ccda225cde225d05794d0678ad191acd1e3a5d46794d4819dd4e19dd5a3a5d5e1aad5e1ac0558d90a33b210e56c2ab7b22ac7b23507b54e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988adea11d20a32448a34448b910dec0c690c19320c1a320ccc16b ++
      wordBlock 24 9 0xaf554bb05d54b1119cb3519cb3554bb830d6b830f1b83448b8346e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m196948.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 60 0xb15173b15d61b830cab830eeb8346eb900dab9041db9144cb91474bb4403c1966ec19674c1a68dc1a6b1c430e6c45174c4e15cc5a691c8678dc8e19dc8e794c9e1aacc5161cc5333cc822eccc153ccc322ccc333cda205d0578cd0e794d463a2d4678dd4819dd4e794d5e1aa06256906356908c8da08e8da1113b41153b42ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c7291b486bd519723859a92069ab206a83d22ab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m196948.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 60 0xb830f1b8346eb83d61b90173b90425b90ca5c1a6a5c4514bc45794c5a0eec5a6a5c5a6a8c5a6b1c8c1aac9e1aac9e3a5cc514bcc515ccc5161cc5333cc815ccc8216ccc318ccc32accc650ccc690d0e19cd1e3a5d46225d463a5d4e794d5e1aad5e2250558990a33320a33b210e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a4862989062c8907601b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c650c19320ccc16b ++
      wordBlock 24 4 0xab4d0bb05d54b3554bb830d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m177994.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 60 0xb830eeb8342eb900e6b900eeb9041db90433b910dab91426b9145cc1a0e9c1a68dc1a6b1c45154c45794c5a685c8e794cc5322cc5333cc8169cc8173ccc153ccc169ccc213ccc233d0678dd1e1aad1e3a2d463a2d4668dd4678dd46794d4e19d06256906356908c8da08e8da1113b41153b429eb222ec54335a40535e4054f580353564c5998065998c6705a4c706a4c7291747291b486bc919722059ab206a83d22a86d22ab40daab419ac43691c45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m177994.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 26 0xb15d73b50c9db7241dc8e79dd4638ad830cad8866ed9922e0558e10a338a10e5542556b125aae129eb2a35079d4a3d2a4b478a4e0d736e01736ec17390ea5c929d54988aeeb5019dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m354358.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 34 0x5a38ee62cb33729194729a547608337628b1872c9d94822e94e39494e39d97239da34d0aa83d0aa8618aa86194ab418aab4d0ab830cab9041dc1966ec1a6a1c5a161c5a6a1cc5161cc822e0558e10a338a10e55429eb2a35079d4e0d7353579c86bd71988aee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m196894.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 40 0x62cb337628b194822e94e39494ec9d97221d97239da1145ca32c9da34d0aa86194ab418ab9041db90433b9145cc1966ec1a6a1c430cac45154c5a161c5a6a1cc5154cc821dcc822eccc32a0558a10558e10a330a0a338a10e45410e55429eaea29eb2a35079d4e0d334e0d7353565c86bd71988a6e988aee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m177940.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 41 0x8c794111d612d581d5a32336631738ecd5494e42e991ae1a1ad2aa8e0eeb1519dc296b1c63173c8e0ee29eae13506b135a42e4e0d2a4f481d53578a7601aa86bd54988a5cb900f1c5a0eecc815c05589d0a333310e46e2ac79435e42e4f581d519d61622b0a729171872aca9ab233a11ca1ab419cc0c654c5a0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m238402.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 20 0x872aca98881d9ab233a83ae1c0c654c5ad610620ea08c19c08e0ee11519d2ab33351e46e6296b162c65476278a87589da32b0ab91ae1c1ad2acccd54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m181540.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m62002,[input0]⟩,⟨cubeModes.m62002,[input1]⟩,⟨cubeModes.m22636,[input2]⟩,⟨cubeModes.m22636,[input3]⟩,⟨cubeModes.m9514,[input4]⟩,⟨cubeModes.m9514,[input5]⟩,⟨cubeModes.m60544,[input6]⟩,⟨cubeModes.m354574,[input7]⟩,⟨cubeModes.m236476,[input8]⟩,⟨cubeModes.m236476,[input9]⟩,⟨cubeModes.m197110,[input10]⟩,⟨cubeModes.m197110,[input11]⟩,⟨cubeModes.m79012,[input12]⟩,⟨cubeModes.m79012,[input13]⟩,⟨cubeModes.m183988,[input14]⟩,⟨cubeModes.m183988,[input15]⟩,⟨cubeModes.m22150,[input16]⟩,⟨cubeModes.m22150,[input17]⟩,⟨cubeModes.m60058,[input18]⟩,⟨cubeModes.m60058,[input19]⟩,⟨cubeModes.m354412,[input20]⟩,⟨cubeModes.m196948,[input21]⟩,⟨cubeModes.m196948,[input22]⟩,⟨cubeModes.m177994,[input23]⟩,⟨cubeModes.m177994,[input24]⟩,⟨cubeModes.m354358,[input25]⟩,⟨cubeModes.m196894,[input26]⟩,⟨cubeModes.m177940,[input27]⟩,⟨cubeModes.m238402,[input28]⟩,⟨cubeModes.m181540,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span62002 : cubeModes.m62002.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span22636 : cubeModes.m22636.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span9514 : cubeModes.m9514.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span60544 : cubeModes.m60544.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span354574 : cubeModes.m354574.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span236476 : cubeModes.m236476.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span197110 : cubeModes.m197110.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span79012 : cubeModes.m79012.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span183988 : cubeModes.m183988.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span22150 : cubeModes.m22150.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span60058 : cubeModes.m60058.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span354412 : cubeModes.m354412.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span196948 : cubeModes.m196948.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span177994 : cubeModes.m177994.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span354358 : cubeModes.m354358.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span196894 : cubeModes.m196894.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span177940 : cubeModes.m177940.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span238402 : cubeModes.m238402.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span181540 : cubeModes.m181540.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows40
