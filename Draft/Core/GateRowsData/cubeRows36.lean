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

namespace Seven.GateBits.cubeRows36

def input0 : Chunk := ⟨0,
      wordBlock 24 20 0x5a046e746794869d5487289d98881d98ea5ca11a5ca34b0aab219db83acac45d61c590ee05115c0a20f110c1aa3552334e342e74579498e81dcc3d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m43750.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 28 0x9ab0f1b9081dcc842e11519c2d03332d53332ec33335023351946e5a046e5a346e6226b16296547067947297947626b187289d94889d94e89da11a5ca34b0aa83b0ac1aca1c43d61c45d61c5ad61cc5d61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m30628.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 37 0x715a5c75089d77289d991a5ca0cd2aa1946ea1aca1a8cd2aa9ed2aaa30f1aa3d2ab8842eb9942eba046eba342ec226b1c29654c2c333c55173c556b1c630eecd5233ce0333cec23328e7942c842e34842e34e7944d081d515d6159081d71e1aa863aca9602339a3acabab0f1c7515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m295984.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 44 0x77289d85ad61875aca94ea5c94ed2a95aca197219d9880ee98842e990233991a5c9a96549ab0f1a3289da83d61a86d54a8cd2aa8ed2aaa3d2aab419db9081db9115cb9942eb9946eba00eeba042eba30eeba342ec0c1aac226b1c29654c4378ac43acac556b1c5aae1c62171c630eec63171c6b6b1cc5654cc815ccc881dcd0333cec333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m61975.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 60 0x7ab8d695eca5988d2b9a9c909ab2359ab332ab419dab454bad5d61af554bb05d54b3519cb90235b9942eb9946cba042bba30f1ba346ec5a0eec5a3a5c6b6b1c8678accc690cd5171cd5233ce0235cec233cec332d1e3a5d46225d4678ad5e1acd5e3a50558990a33320a33b210e56c2ab7b22ac7b23507b54e0d2b4e0d6b519d6c622a48622b0862c8907621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900deb910dec0c650c19320c1a320ccc16b ++
      wordBlock 24 1 0x77289d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m239122.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 60 0x9ab302ab4403ad5174ad5d61b35543b8846eb900f1b9081dba046eba30eeba30f1ba342eba346ec1a0e9c226b1c45794c45ae1c630eec8e794cc815ccd5173cd5333ce0173ce0333cec302d0e1aad4678dd4819dd4e19dd5a20506256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691 ++
      wordBlock 24 2 0x972203991ae6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m239122.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 43 0x735a5c74e81d77289d855d6195aca1983ae1991a5ca1946ea1aca1a8cd2aaa31aab8842eb990eeb9946eba30eeba346ec226b1c29654c2c333c556b1c626b1c630f1c63171cd0173cd5333ce0233ce0333cec173cec23328e7942c842e34842e34e7944d081d4d5d61515d6171e1aa863aca9602339a02339a3acaaab0f1c7515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m121024.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 60 0x9a9233a06ca5a3289da8cd2aa8ed2aa900deaa30f1ab454bb9946eba042bba342eba346ebb50d9c2c333c438d6c5a3a5c5e0eac626b1c630f2c6b0f2c6b6b1cc5794cc8656cd0235cd0333cd5333cda225ce0333cec233cec3320558990a333210e46c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900deb910dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m81658.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 60 0x9b5a5ca1aca9a32881a34446a911b4a950f1ab4303b83ca1b83d22b90233b9081dba046ebb4403bb5403c0668dc0c0eac0c691c1946ec1e322c29674c43322c4e0eac4e15cc5a385c6268dcc5322cc5654cc819dccc813cccb1acd5173cda205ce017306256906356908c8da08e8da1113b429eae22ec4032ec54335a40535e4054f48034f580353578c5998c6706a4c7291747291b486bc919723859a92069ab206a83d22ab419ac43691c45691c5a0e9c5a169 ++
      wordBlock 24 2 0x9743829b4ada⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m81658.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 59 0x9ab6569b3adea8ed2aa9ed2aab454bb838d6ba042eba342eba346ebb040bc01656c1a3a5c226b5c2c333c438d6c5a0eec626b1c6b0f2c6b6b1cc5320cc554bcc881dccc1aacd0235cd0333cd5333cd816bce0235ce0333cec3320558990558d90a33320a33b210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m68536.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 57 0xa3419aa96d22b8846eb9081db91174b930daba040dba30eeba346ebb1406bb3406c29674c4b0eec4d691c6268dc630eecc815ccc842eccc1aaccc813ccd169cd0333cd5173cd5333cdd203ce0333cec30206256906356908c8da08e8da1113b41153b429eb222ec4032ec54335a40535e4054f48034f580353578c5998c6706a4c7291747291b486bd519722059723859a92069ab206a83d22a86d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m68536.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 31 0x11517311519c2ac3332d52332ec2332ec3333502334e042e51946e5a042e5a046e5a346e6226b162965470665470678a74678a87289d94e81d97281d98881da11a5ca34b0aa83ae1a86b0ab83acac0cd2ac1aca1c45ca1c45d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m182260.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 31 0x11519c2ec2332ec3333502334e042e59942e59946e5a342e6226b162965470565470678a70679472965474678a7626b187289d94e81d97281d97289d98881da83ae1a83b0aab4acab83ae1b91a5cc0cd2ac1aca1c43ca1c45d61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m64162.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 31 0x2d03332ec23335023351946e59946e5a042e5a346e6226b17056547057947067947467947626b187289d94889d97281d98881da11a5ca34b0aa83acaa83ae1a86b0ab91a5cc0cd2ac1aca1c43ca1c45d61c5aca1c5ad61cc5d61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m24796.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 34 0x2d02332d53333502334e042e59946e5a042e5a046e5a342e5a346e6226b162965470579470665470678a72965474678a7626b187289d94881d94889d94e81d97289da83acaa83ae1a83b0aab4acab83acab91a5cc1aca1c45ca1c45d54c5aca1cc5d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m11674.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 23 0xc2c233c7219d06346e08e89d1153332ab6b12d5ae134842e51ed2a59081d5a378a706b0a760173762171875a5c94ed549a3acaaab0f1b9019db9119cbab0f1c45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m119566.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 38 0xa346e10e89d1152332d5a5c35aae14f478a5a36b16220f17600ee94ed2a9a9d54a1115ca3219db90173b9115cc0c1aac190eec4378acc819dccc1aa06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173762171875a5c94ed54a83ca1b9019db9119cc45654cc80eeccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m62704.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 41 0x8ec33394ea9d95aca1972b9d988a1d988c6e988cee9a92339a9c54aa30f1aa3d2aab450aad5173ad5d61b15173b15d61b3519cb834cab900f1b9946eba00eeba346ec226b1c5a2a1c630eec636b1c6b6b1c8e794cc5361cc5754ccc12acd0333cec173d06654d0e1aad0e794d4678ad46794d4819dd4e794d5e1aa⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m236449.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 42 0x6a30f16a3b0a80cd2a834b0a8ac3338b4b0a8ec333a55173ac5d54ac5d61ad5173ad5d61b05d54b05d61b15173c8378ac86794c8e19dd05794d06654d0678ad0e1aad0e794d4678ad46794d4e794d5e1aa2556b125aae126b6b149ed2a4a3d2a4b478a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m413596.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 41 0x715a5c77219d77289d845d6195aca1983aca983ae1991a5ca0cd2aa1aca1a8cd2aaa3d2ab8846eb990eeb9946eba046eba346ec226b1c2c333c55173c556b1c630eec63171cd0333cd5333ce0333cec233cec33328e7942c842e34842e34e7944d081d4d5d6159081d75e1aa863aca9602339a3acaaab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m295498.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 54 0x9abcd69ac2339b2a589b4a589b5ad9ab450baf515caf540bb3519cb83c56b9005eb9105eb9946cba346ebb50d9c5a2a5c5a361c626b1c6b171c6b6b1c9e3a5cc570bcd0173cec332d46225d4e1ac0558990a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5e988adea11d20b910dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m256132.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 58 0xa8cd13b15173b35543b83ce6b900dab91c66b99444ba30f1ba346ebb4403c0c691c1e322c2c302c45753c4c0eac6268dc8e1aac8e794c9e385ccc12accc713cd5174cda169cda205d0e19dd4668dd4e19d06256906356908c8da08e8da1113b41153b429eb222ec4032ec54335a40535e4054f48034f580353564c5998065998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m256132.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 39 0x74e89d85aae1991a5ca1aca1a8c0eaa8cd2aaa3d2ab9942eb9946eba30eeba346ec226b1c29654c55173c62171c63171c6b6b1cd0173cd0233cd5333ce0333cec173cec33328e7942c842e34842e34e7944d081d4d5d61515d6159081d71e1aa75e1aa863aca9602339a3acaaab0f1c7515ccf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m138034.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 55 0x9902339902359a9cd69abcd69b1a5c9b3a5eaf515caf540bb1519cb83448b83c56b9946cba046eba346ebb00debb10debb30dec4a159c636b1c6b6b1cc5320ccc12bcd0235cd0333cd5233cdd16cce0235cec332d05654d463a5d46794d4819dd5e2250558990558d90a333210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b519d6c51ed6c622b086298907601b57621b5872ad9875ad9988a5e988adea11ca0c0c650⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m243010.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 56 0xb35543b8344cb880eeb900dab91074b930f1b9946eba046eba346ec4d691c8e1aac9e385ccd169cd0333ce0233cec302d0e19dd4668dd4678dd46794d4819dd4e1aad4e794d5a385d5e1aa06256906356908c8da08e8da1113b41153b429eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bd519722059723859ab206a83d22a86d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m243010.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 42 0x47289d57289d683ae1686b0a6a3b0a6ab0f1783ae17a3aca80cd2a82c33388cd2a88ed2a8ac3338b4aca8ccd2a8ec233a43ca1a45d54ac5d54ad5d61b05d54b15173b3519cc8e19dc8e794d0678ad0e654d4e794255ae125aae126b6b149ed2a4a3d2a4b478a6e01736ec17390ea5c929d54b5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m356734.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 58 0x77289d7ab8167ab8d69a9c569a9cd69ab0f29ab2f19abc16ac5d54ad5173af454baf540bb83c56b90233b9946cba30f1ba342eba346ec45754c636b1c6b6b1cc570bcc881dcc881ecd0173cec332d1e3a5d46225d463a5d5e1aad5e225d5e3a50558990558d90a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b519d6c51ed6c622a48622b0862c8907621b5872ad9875ad9988a5ea11ca0a32448b900dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m238636.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 60 0x762ca977289d7a3aca990ae6991226991a66999a669a9674ac5d13ad5173ad5d61b900f1b9081db91c66b91ce6ba342eba346ec45361cc8613ccc169cd5174cd5333ce0333cec302d0e15cd463a2d46794d4e19dd4e794d5e20506256906356908c8da08e8da1113b41153b429eb222ec4032ec54335a40535e4054f480353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m238636.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 38 0x71519c715a5c74e81d74e89d75089d77219d845d61855ca185ad61991a5ca1aca1a8cd2aa8e19daa3d2ab8846eb990eeb9946eba30eeba346ec29654c62171c626b1c630eec6b6b1cd0233cd5333ce0333cec173cec33334842e34e794515d6159081d75e1aa9a02339a3acabab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m120538.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 60 0x9ac233ab44caab450baf515caf540bb05d54b3519cb3554bb83c56b83ce1b90233b90235b9081ec03656c438d6c4554bc4c16bc5a16cc5a2e1c5a361c5e0eac9e3a5cc5754cc881dccc710cda225cde225d05654d4819dd4e794d5a225d5e1aad5e3a50558d90a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a4862989062c8907621b5872ad9875ad9988adea11ca0a32448b900deb910dec0c650c19320c1a320ccc16b ++
      wordBlock 24 2 0x9a9c549a9c56⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m199270.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m43750,[input0]⟩,⟨cubeModes.m30628,[input1]⟩,⟨cubeModes.m295984,[input2]⟩,⟨cubeModes.m61975,[input3]⟩,⟨cubeModes.m239122,[input4]⟩,⟨cubeModes.m239122,[input5]⟩,⟨cubeModes.m121024,[input6]⟩,⟨cubeModes.m81658,[input7]⟩,⟨cubeModes.m81658,[input8]⟩,⟨cubeModes.m68536,[input9]⟩,⟨cubeModes.m68536,[input10]⟩,⟨cubeModes.m182260,[input11]⟩,⟨cubeModes.m64162,[input12]⟩,⟨cubeModes.m24796,[input13]⟩,⟨cubeModes.m11674,[input14]⟩,⟨cubeModes.m119566,[input15]⟩,⟨cubeModes.m62704,[input16]⟩,⟨cubeModes.m236449,[input17]⟩,⟨cubeModes.m413596,[input18]⟩,⟨cubeModes.m295498,[input19]⟩,⟨cubeModes.m256132,[input20]⟩,⟨cubeModes.m256132,[input21]⟩,⟨cubeModes.m138034,[input22]⟩,⟨cubeModes.m243010,[input23]⟩,⟨cubeModes.m243010,[input24]⟩,⟨cubeModes.m356734,[input25]⟩,⟨cubeModes.m238636,[input26]⟩,⟨cubeModes.m238636,[input27]⟩,⟨cubeModes.m120538,[input28]⟩,⟨cubeModes.m199270,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span43750 : cubeModes.m43750.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span30628 : cubeModes.m30628.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span295984 : cubeModes.m295984.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span61975 : cubeModes.m61975.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span239122 : cubeModes.m239122.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span121024 : cubeModes.m121024.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span81658 : cubeModes.m81658.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span68536 : cubeModes.m68536.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span182260 : cubeModes.m182260.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span64162 : cubeModes.m64162.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span24796 : cubeModes.m24796.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span11674 : cubeModes.m11674.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span119566 : cubeModes.m119566.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span62704 : cubeModes.m62704.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span236449 : cubeModes.m236449.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span413596 : cubeModes.m413596.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span295498 : cubeModes.m295498.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span256132 : cubeModes.m256132.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span138034 : cubeModes.m138034.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span243010 : cubeModes.m243010.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span356734 : cubeModes.m356734.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span238636 : cubeModes.m238636.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span120538 : cubeModes.m120538.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span199270 : cubeModes.m199270.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows36
