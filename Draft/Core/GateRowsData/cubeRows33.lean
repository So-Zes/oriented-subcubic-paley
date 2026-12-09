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

namespace Seven.GateBits.cubeRows33

def input0 : Chunk := ⟨1,
      wordBlock 24 57 0x9ac2339b4adaa32c9da3544caf554cb1119cb9946eba042eba30eeba342ebb240dbb40dac1966ec1a6a9c1e322c2c333c4c0eac6268dc6b171c6b6b1c8e794cc8153cc822ecd515ccda205ce0233d0e654d4819dd4e1aad5e3a206256906356908e8da1113b41153b429eb222ec4032ec54335e4054f580353564c53578c5998065998c6705a4c706a4c72917486bc9186bd519722059723859ab206a83d22ab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m256636.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 38 0x855d61aa31aaaa3d2ab8846eb990eeb9946eba00eeba042ec226b1c29654c2c333c55173c556b1c62171c626b1c630f1c6b6b1cd0333cd5233ce0233cec23328e7942c842e34842e34e7944d081d4d5d61515d6159081d71e1aa75e1aa863aca9602339a02339a3acaaab0f1bab0f1c7515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m138538.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 38 0x5089d0a033312046e2a97942d942e36979436b6b14dad614ded2a51ad615b281d603b0a606b0a7201737231aa7631aa874aca96c2339b4aca9b5a5ca03ca1a05ca1a950f1b950f1c05654c06654c480eec4e15ccce15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m99172.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 35 0x8f4b0a98822e9b1a5c9b3acaa7515ca86194a9619dac5d61ad0173b05d61b1119cb3515cb830cab83ca1b9041db90433b9145cc01654c0c0eac0c32ac1966ec430cac450e1c45154c4d15cc5a6a1c8e794c9e1aacc5154cc5794ccc32ad0e654d1e1aad4e794d5e1aa⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m184465.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 38 0x663aca6a3b0a6ab0f17a3aca834b0a8ac3338b4aca8ccd2a8f4b0aa43d61a55173ac5d61ad515cad5d61b1119cb15d61c86794c8e0ead05794d0e1aad0e794d1e1aad4e794d5e1aa2556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6ec17390ea5c929d54935a5cb7219dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m361612.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 56 0x9902259a9d549abad69b1a489b3acaab4d0baf515cb0554bb1519cb15d61ba042eba046ebb040bbb10dec456a1c4a0d9c4d0d9c6b6b1c86794c9e1accc5154cc832bccc690cd5233cdc320cec333d063a5d4678ad5e1ac0558d90a33320a33b210e46c2ac7b23506b53507b54e0d2b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9988adea11ca0a11d20a32448a34448b910dec0c650c0c690c19320c1a320⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m243514.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 60 0x9b1a5c9b3adaa961b4af554cb151b4b3554cb880eeb990eeba042eba046ebb040dbb0446bb1406bb30dac4d169c5d169c8e794ccc1aaccc213ccc32accd169cd0233cd5333cdd169ce0233ce0333d0e15cd4668dd4678dd4819dd5e205d5e3a206256906356908c8da08e8da1113b41153b429eb222ec4032ec54335e4054f48034f580353578c5998065998c6705a4c706a4c7291747291b486bc919722059723859a92069ab206a83d22ab419ac43691c5a169 ++
      wordBlock 24 1 0x9abd51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m243514.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 60 0xb1519cb3554bb83d61b950f1bb10debb1448bb2448bb540bc0c6a8c196a0c1a660c4816bc4b0eec4b159c5a6a5c5a6a8c5d16cc5e0eac8c1aac8e794c9e3a5ccc32bccc650cdc16bcde225d05654d0e1acd0e654d4819dd4e794d5a3a5d5e2250a33320a33b210e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a4862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900deb910dec0c650c19320c1a320ccc16b ++
      wordBlock 24 3 0xa961b5ab519cb15173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m204148.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 58 0xa961b4b15174b151b4b83d51b910e6b950f1bb040dbb30dabb40dac03322c0c31ac0c32ac1a6a9c1e302c4c0eac8e1aacc5794ccc31acd8226cdc203cdd169cde205d0e15cd0e1aad4668dd4819dd4e794d5a385d5e3a206256906356908c8da08e8da1113b41153b429eb222ec54335a40535e4054f580353564c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m204148.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 56 0xab519cb83d61ba346ebb10debb1448bb540bc196a0c29656c2c6b0c4378ac480eec4e0eac5a6a5c6b171cc5154cc5794cc6225cc832bccc1aacd0225cd916ccd9320cdc16bcde16ccec3330558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5ea11d20a32448a34448b900deb910dec0c650c0c690c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m86050.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 55 0xa3544cb910e6b91474ba046ebb040dbb240dbb30dabb40dabb544cc04322c1e322c226b1c2c333c450e1c5e0eac6268dcc514ccc821dccc1aaccc32accd15ccd0233cd8226cda205ce0233cec23306256906356908c8da08e8da1113b41153b429eb222ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c72917486bc9186bd519722059723859a92069ab206a83d22ab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m86050.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 40 0x72da54976b0ab3619dc0966ec5b161c5b6a1c9b0ee2d842e35842e36a6b136e7944dcd2a4f081d51dd615b081d604b0a7251737261aa873aca9682339a82339b1a5c9b3acaa02ca1a9619db930f1ccd15c05289d0a433310946e29bae13526b14e4d2a53678a624b0a72d17386dd54ab619dc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m191026.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 60 0x9b2a489b4acaab4d18ab519caf515caf540baf554bb15d61b3519cb3554bb90173b90235b90ca5b91460b950f1bb2448c438d6c5a0e1c5a6a5c5a6a8c5aae1c5e16cc8e794c9e1acc9e3a5cc8816cc881eccc310cd9320d05654d191acd4e794d5a3a5d5e2250558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b519d6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5ea11d20a32448a34448b900dec0c650c19320c1a320ccc16b ++
      wordBlock 24 2 0x9a9d109a9d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m199774.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 60 0x9743829a96749b4adaa3544ca55d61af554cb3554cb830cab900e6b9081db91226bb40dabb5444c19646c19666c1966ec1a0e9c1a169c1a6a9c1e322c43322c5aae1c9e3a2cc842eccc1aaccc32accc813cd9206cd9226cde205d5e1aad5e3a206256906356908c8da08e8da1113b41153b429eae229eb222ec54335a4054f480353564c599806705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m199774.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0x9abad69b2a48a8ed2aa901b5ab454bab478aab4d18b90235b90ca5b9115cb9181eb91d20ba042eba30f2ba346ebb2448c2c670c4378ac438d6c45ae1c63171c6b0f2cc5654cc5794cc821ecc832bcc881eccc650ccc690cd5333cd9320cec3330558990a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a4862989062c8907601b57621b5875ad9988a5ea11ca0a11d20a32448b900dec0c650c0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m81676.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 59 0x9abd519b4adaa32c85a32c9da3544ca9119ca9ed2aab48dab900e6b9081dba30eebb240dc19646c1966ec19a66c29674c2c333c4c0dac5a6a9c630f1c63171cc514ccc5691cc8153cc842eccc32acd0233cd515ccda205ce0173ce023306256906356908c8da08e8da1153b429eae229eb222ec4032ec54335a4054f580353564c53578c5998065998c6705a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m81676.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 39 0x5089d0953330a033312046e12346e2a97942d942e35942e4dad614f281d51ad6152378a5b281d606b0a623b0a7231aa7631aa874aca96c2339ac2339b4aca9b5a5ca03ca1a15ca1a9019da950f1b950f1c05654c0e654c480eec4e15ccce15c29aae13556b14e3d2a53478a72c173869d54c590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m42310.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 59 0x972c9d988d6b9abad69b1a489b3acaab4d0bab4d18af515cb0554bb1119cb15173b15d61b83ca1b90235b91460bb1448c1a6a5c5a161c5a6a5c5aae1c8e19dcc8816ccc318ccc690cdc320d063a5d0e794d4678ad4819dd4e1acd4e794d5a3a50558990558d90a33320a33b210e56c2ab7b23506b54e0d2b519d6c622a48622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a11d20a34448b900dec0c650c0c690c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m186652.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 60 0x96e3859abac69b32069b3adaaf554cb1519cb15d61b900e6b91174b91226b91674bb0446bb144cbb30dac1a6a9c4d15cc5a6a9c5d0e9c8c1aac8e794cc8153ccc1aaccc32acccb1acd8303cdc322d06794d0e15cd4e19dd5e205d5e3a206256906356908c8da08e8da1113b41153b429eae229eb222ec54335e4054f48034f580353564c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m186652.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 60 0x9b3acaa94d20aa3d2aab478aab4d0bb83d61b90173b90235ba040bba046eba30f2ba342ebb10dec2c6b0c438d6c4a690c5a6a5c6b171c6b6b1cc5654cc5794cc5b0bcc819dcc881eccc22bcd0225cd5173ce0333cec3330558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c622a48622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a11d20a32448a34448b900deb910dec0c650c0c690c1a320cc816bccc16b ++
      wordBlock 24 2 0x9abad69b1a48⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m68554.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 58 0x999ae6a9419aa961b4a9ed2aab319ab9081db91426b91474ba00eebb040dbb0446bb30dabb3446c4d169c636b1cc5654cc842eccc813cccb1accd15ccd0226cd515ccd8303cdd169cdd303ce0233cec203cec233cec33306256906356908c8da08e8da1113b41153b429eae229eb222ec54335a40535e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a86d22ab419ac43691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m68554.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 59 0xa961b5ab519cb83ca1b83d61b9141eb91d20bb10debb2448bb540bc06654c1aa60c4378ac4b159c5a320c5a3a5c5a6a5c5aae1c5e16ccc5161cc5654cc5794cc6225cc819dcc8656cc881eccc22bccc310ccc650cd916ccd93200558d90a33b210e46c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a4862989062c8907601b57621b5872ad9875ad9988adea11ca0a11d20a32448a34448b900deb910dec0c690c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m29188.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 57 0xa11474a9619da961b4b91474bb040dbb240dbb30dabb40dac03322c0cb1ac0e654c19a66c1a6a9c1e322c458d1c4c0eac5a885cc5161cc5654cc578cccc31acd8303cdc32206256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m29188.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 36 0x35281d53689d59b66e72dd5497639d976c9d98942eab678aab6d0ac0966e2ae79435842e4f081d51dd617251737661aa873aca9a8233b930f1c01654ccd15c05289d0a433310946e29bae13526b14e4d2a53678a624b0a72d17386dd54989a5ca12ca1ab619dc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m16066.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 34 0x74e15c9a9394a3241dba31aac1922ecd50f10552332d56b14f478a5a3d2a6220f162c173746aca94ea5ca1115ca3219db83d61c0c1aac190ee06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a762171875a5c94ed54a83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m237682.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 21 0x28e7942ab6b134842e4d081d4d5d61515d6151ed2a706b0a71e1aa75e1aa762171863aca875a5c9a02339a3acaa83ca1aab0f1b9119cc45654c7515cccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m119584.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 37 0xa342e1152332d56b12d5a5c35aae14f478a5a36b15a3d2a6220f1705ae1746aca746b0a7600ee94ea5c9a9d54a1115ca86d54b83ca1b83d61b9115cc0c1aac4378acc579406346e08e89d1153332ab6b12d5ae151ed2a706b0a760173762171875a5ca83ca1b9019dcc80eeccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m80218.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 36 0x2d56b12d5a5c35aae14f478a5a36b15a3d2a6220f162217162c173705ae1746aca94ea5c94ed2a9a9d54a1115ca1119ca3219da86d54b83d61c0c0eac0c1aac190eec4378acc579406346e08e89d1153332ab6b151ed2a706b0a760173875a5ca83ca1b9019dc45654cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m185194.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 36 0x63281da1942ec2c2332d56b12d5a5c5a36b15a3d2a6220f1705ae1746aca7600ee94ea5c94ed2aa1115ca86d54b83d61b90173c0c1aac4378acc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173875a5c94ed54a83ca1b9019dc45654cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m67096.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 37 0x9689d10e32a1253332daae135a5614f48ca5b478a969d549a9394a3241d2d56b1746aca94ea5c94ed2aa1115ca1119cb83ca1c0c0eac0c1aac190eec4378a06346e08e89d1153332ab6b12d5ae15a378a706b0a760173762171875a5ca83ca1b9019db9119cc45654cc80eeccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m27730.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m256636,[input0]⟩,⟨cubeModes.m138538,[input1]⟩,⟨cubeModes.m99172,[input2]⟩,⟨cubeModes.m184465,[input3]⟩,⟨cubeModes.m361612,[input4]⟩,⟨cubeModes.m243514,[input5]⟩,⟨cubeModes.m243514,[input6]⟩,⟨cubeModes.m204148,[input7]⟩,⟨cubeModes.m204148,[input8]⟩,⟨cubeModes.m86050,[input9]⟩,⟨cubeModes.m86050,[input10]⟩,⟨cubeModes.m191026,[input11]⟩,⟨cubeModes.m199774,[input12]⟩,⟨cubeModes.m199774,[input13]⟩,⟨cubeModes.m81676,[input14]⟩,⟨cubeModes.m81676,[input15]⟩,⟨cubeModes.m42310,[input16]⟩,⟨cubeModes.m186652,[input17]⟩,⟨cubeModes.m186652,[input18]⟩,⟨cubeModes.m68554,[input19]⟩,⟨cubeModes.m68554,[input20]⟩,⟨cubeModes.m29188,[input21]⟩,⟨cubeModes.m29188,[input22]⟩,⟨cubeModes.m16066,[input23]⟩,⟨cubeModes.m237682,[input24]⟩,⟨cubeModes.m119584,[input25]⟩,⟨cubeModes.m80218,[input26]⟩,⟨cubeModes.m185194,[input27]⟩,⟨cubeModes.m67096,[input28]⟩,⟨cubeModes.m27730,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span256636 : cubeModes.m256636.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span138538 : cubeModes.m138538.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span99172 : cubeModes.m99172.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span184465 : cubeModes.m184465.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span361612 : cubeModes.m361612.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span243514 : cubeModes.m243514.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span204148 : cubeModes.m204148.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span86050 : cubeModes.m86050.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span191026 : cubeModes.m191026.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span199774 : cubeModes.m199774.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span81676 : cubeModes.m81676.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span42310 : cubeModes.m42310.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span186652 : cubeModes.m186652.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span68554 : cubeModes.m68554.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span29188 : cubeModes.m29188.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span16066 : cubeModes.m16066.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span237682 : cubeModes.m237682.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span119584 : cubeModes.m119584.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span80218 : cubeModes.m80218.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span185194 : cubeModes.m185194.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span67096 : cubeModes.m67096.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span27730 : cubeModes.m27730.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows33
