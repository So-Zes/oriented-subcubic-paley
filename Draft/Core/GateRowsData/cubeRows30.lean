module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix01121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows30

def input0 : Chunk := ⟨1,
      wordBlock 24 54 0xa961b4b90c66b91c66b9946eba042eba046eba30f1bb040dbb30dabb3446c458d1c45ae1c4d0e9c626b1c6b6b1cc842eccc1aaccc613ccd169cd0173cd0333cdd169ce0233ce0333cec23306256906356908c8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc919722059723859a92069ab206a86d22ab40daab419ac43691c45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m68770.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 57 0xab519cb90235b91ca0b91d20bb10debb2448bb440bbb540bc1aa60c438d6c4816bc4a690c4b159c5a2a5c5a2e1c5a320cc540bcc570bcc6225cc842ecc881eccc650ccc690cd9320cdd16ccde2250558d90a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m29404.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 52 0xb83d22b91174b950f1bb0446bb30dabb3446bb4403c0cb1ac0e654c1a0e9c4c0eac5a569c5a8c1cc4322cc5613cc5654ccc1aaccc753ccd169cce15ccd8303cdd169cdd20306256906356908c8da1113b429eae229eb222ec40335a40535e4054f48034f580353578c5998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab40daab419ac43691c45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m29404.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 37 0xab650aab658ac5b2a1c5b2e112146e35842e36e7944ddd614f081d604b0a7251737261aa9a82339b1a5c9b3acaa02ca1a930f1a9619dc01654c4b0eec4d15cccd15c05289d0a433310946e29bae13526b14e4d2a53678a624b0a72d17386dd54989a5ca12ca1ab619dc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m16282.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 24 0x2c842e2d5ae134e7944d5d61515d6151ed2a59081d5a378a706b0a71e1aa762171863aca875a5c94ed549602339a02339a3acaa83ca1aab0f1b9119cc45654c7515cccc0eacf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m119800.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 38 0x553330a346e10e89d2d56b135aae14f478a5a3d2a6220f162c173706aca746aca7600ee94ea5c9a9d54a1115ca3219da83d61b83d61b90173c0c1aac190eec45794cc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a760173875a5c94ed54a83ca1b9019dc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m67312.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 36 0x729854746b8a7620b194ea9d972a9d988c6e988cee9a9c54a1105ca3209da834caa8350aa83ce1a864caa8650aab44caab450ab9105cc0c12ac432e1c43361c452a1c452e1c5a2a12ab6f12d5b6151edaa5a36f1705b61760033875b5c94edaaa86d94b90033c436cacc802e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m85780.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 38 0x629854729954746b8a7620b186b2f1972a9d988cee9a9c54a3209da3450aa834caa8358aa864caa8650aab44caab450ab834cab9105cc0c12ac1a2a1c432a1c43361c452e1c5a2e1c5a361cc53612ab6f12d5b6151edaa5a36f1705b61760033875b5c94edaaa86d94b90033c436cacc802e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m28918.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 36 0x729854746994746b8a7620b1872a9d94ea9d972a9d972b9d988c6e988cee9a9c54a1105ca3209da3450aa8350aa83ce1a8650aa8658aab44cab834cab9105cc1906ec432a1c452e1c45754c5a2a1ccc12a2ab6f12d5b6151edaa5a36f1705b61760033875b5c94edaab90033⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m66826.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 34 0x5089d0953330a033312046e12346e295ae12d942e35942e4f281d52378a5b281d603b0a606b0a7631aa84ed5496c2339ac2339b5a5ca03ca1a05ca1a15ca1b950f1c05654c06654cce15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m218782.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 20 0x3502335a046e70679472c173869d5487289d98881dab219dab4b0ab83acac1aca1c590eecc5d54cc5d6105115c0a20f13552334e342e74579498e81d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m43822.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 60 0x9b4aca9b5ad9ab4d10ab4d20ab4d2baf515cb15d61b3515cb9942eba040bba30f2bb2448bb540bc4c0eac5a688c5a6b5c6b6b1c8e794c9e1accc819dcce15ccd0225cd515ccd5333cec333d0678ad46225d46794d4e794d5e2250558990a333210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5ea11ca0a11d20a32448b910dec0c650c0c690c19320cc816bccc16b ++
      wordBlock 24 1 0x9b2ad9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m256690.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 57 0x96c2339ac2339b4adaa3544cad5d61b111b4b3554cb8846eb9040db9144cba040dba30f1bb4403c0c333c0e654c226b1c2c333c636b1c9e322cc5794ccc322cda169cde205ce0333d4668dd4e1aad5e38506256906356908c8da08e8da1113b41153b429eae22ec4032ec54335a40535e4054f48034f580353564c5998065998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m256690.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 37 0x94ed2a96c2339abae19ac2339b5a5ca1146ea3289da34d2aa830f1a83d61a86d2aab41aaab4d2ab83ca1b90233b950f1c0c1aac0c333c0e654c190eec1a6b1c43171c436b1c4378ac45794c45ae1c480eec4e15cc5a171c5a6b1c5e0eacc515ccc5233cc819dcc8333cc881dcce15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m22681.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0xab4d2baf515caf554bb05d61b15d61b8346eb838d6b83ca1b90235b91d20bb4448bb540bc190eec4378ac5a688c5a690c5a6b5c8e794c9e0eac9e3a5cc515ccc5654cc819dcccb18cd9320d0e654d1e3a5d46225d46794d4e794d5a3a5d5e1acd5e3a50558990558d90a333210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b5872ad9875ad9988a5ea11ca0a11d20a32448c0c690c19320ccc16b ++
      wordBlock 24 3 0x9b4aca9b5ad9ab4d20⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m199828.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 60 0x9b4ada9b5a5ca34d22a3544ca7554ca911b4a950f1ac5d13ad5d61af554cb8346eb900eeb9081dbb2405bb40dabb5403c1a0e9c1a385c1a6b1c1e322c4578cc4c0eacc8173cc8303cd9226cda205cde322d0e1aad4668dd4e1aa06256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6706a4c7291b486bc9186bd519723859ab206a83d22ab40dac43691c45691c5a0e9c5a169 ++
      wordBlock 24 3 0x96c2339abae69ac233⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m199828.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 60 0x98842e9a9a609b4acaa8ed2aab4d10ab4d2bab50d9b838d6b90173b91ca0b9946eba040bba30f2bb4448bb540bc4378ac438d6c5515cc5a688c6b0f2c6b6b1cc554bcc5b0bcc819dcc881eccc690cd0225cd5333cd9320cda320cec2330558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5ea11ca0a11d20a34448b900dec0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m81730.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 60 0x9abae69b22059b42039b4adaa1aca9a3544ca911b4aa3d2ab880eeb90446b9081db91226ba040dba30f1c19654c1a0e9c1e302c2268dc29674c2c333c45ae1c5aae1c5e0eac63171c636b1cc5654cc5691cc819dcc8226cc8333ccc233ccc303cd515ccda205ce017306256906356908c8da1113b41153b429eae229eb222ec54335e4054f48034f580353578c5998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m81730.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 38 0xc08333c0889d04e89d05089d0953330a033312046e295ae12d942e35942e36b6b14dad614ded2a4f281d52378a5b281d603b0a623b0a7631aa84ed5496c2339ac2339b4aca9b5a5ca05ca1b950f1c06654c0e654c4e15ccce15c29aae13556b14e3d2a53478a72c173869d54ab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m42364.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 56 0x972ca89b5ad9ab4d2bb83d61b8540bb9146eb91d20bb1448bb2448bb30debb50d9bb540bc01320c438d6c4816bc4a690c4b0dec5a6b5c5d16cc5e0eacc5654cc6225cc881eccc650ccc690cce15ccd9320cde16ccde2250558d90a333210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a4862989062c8907601b57621b5872ad9875ad9988a5ea11ca0a11d20a32448a34448b900deb910dec0c650c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m29242.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 54 0xa05d13a34d22a3544ca93d22a94d22b83d61b90446b91226b930f1bb240dbb30dabb5403c1a0e9c1a691c1a6b1c1c322c4b169c4c0eac4d691c4e15cc5a8c1cc5169cc5233cc6322cc817306256906356908c8da1113b41153b429eae229eb222ec40335e4054f48034f580353578c5998065998c6705a4c706a4c7291747291b486bc9186bd519723859a92069ab206a83d22a86d22ab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m29242.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 31 0x1151732ac3332d52332d53332ec2333502334e042e51946e59942e59946e5a046e5a342e62965470565470579470665470678a74679487289d94881d94e81d94e89d98881da11a5ca34b0aa86acaa86b0ab83ae1c0cd2ac1aca1c43d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m24868.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 14 0xb83d61cc57942ab6b12d5ae151ed2a5a378a706b0a762171875a5c94ed54a83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m60589.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01121.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 38 0x2ecaca59979474e15c972d61ba31aacd50f12d56b135aae14f478a5a3d2a6220f162c173746aca7600ee94ea5c9a9d54a1115ca3219db83d61b90173c0c1aac190eecc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a762171875a5c94ed54a83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m237736.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 21 0x6346e08e89d1153332ab6b12c842e2d5ae134e7944d5d61515d6151ed2a59081d5a378a706b0a71e1aa75e1aa863aca875a5c94ed54960233a83ca1c45654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m119638.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 39 0x4846e09089d1203332ecaca599794972d612d56b15a3d2a6220f162c173705ae1746aca7600ee94ea5ca1115ca3219da86d54b83d61b90173c0c1aac190eec4378acc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173875a5c94ed54a83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m80272.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 39 0x2ecaca599794972d612d56b12d5a5c35aae14f478a5a36b15a3d2a62217162c173746b0a7600ee94ea5c94ed2a9a9d54a1115ca3219db83d61b90173c0c1aac190eecc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a875a5c94ed54a83ca1b9019db9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m67150.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 35 0x62c233a3281dc1942e2d56b14f478a5a3d2a6220f1705ae1746aca7600ee94ea5c9a9d54a1115ca86d54b83ca1b83d61b90173c0c1aac4378acc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a762171875a5c94ed54a83ca1c45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m180874.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 35 0x2ecaca599794972d612d56b15a36b15a3d2a6220f162c173746aca7600ee94ea5c94ed2aa1115ca3219db83d61b90173c0c1aac190eecc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a762171875a5c94ed54a83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m62776.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 37 0x2ecaca59979476c173972d61bb519cc1942ecde0ea62217162c173705ae1746aca746b0aa3219da86d54b83ca1b83d61b90173c0c1aac190eecc5654cc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a762171875a5c94ed54a83ca1b9019dc45654cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m23410.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m68770,[input0]⟩,⟨cubeModes.m29404,[input1]⟩,⟨cubeModes.m29404,[input2]⟩,⟨cubeModes.m16282,[input3]⟩,⟨cubeModes.m119800,[input4]⟩,⟨cubeModes.m67312,[input5]⟩,⟨cubeModes.m85780,[input6]⟩,⟨cubeModes.m28918,[input7]⟩,⟨cubeModes.m66826,[input8]⟩,⟨cubeModes.m218782,[input9]⟩,⟨cubeModes.m43822,[input10]⟩,⟨cubeModes.m256690,[input11]⟩,⟨cubeModes.m256690,[input12]⟩,⟨cubeModes.m22681,[input13]⟩,⟨cubeModes.m199828,[input14]⟩,⟨cubeModes.m199828,[input15]⟩,⟨cubeModes.m81730,[input16]⟩,⟨cubeModes.m81730,[input17]⟩,⟨cubeModes.m42364,[input18]⟩,⟨cubeModes.m29242,[input19]⟩,⟨cubeModes.m29242,[input20]⟩,⟨cubeModes.m24868,[input21]⟩,⟨cubeModes.m60589,[input22]⟩,⟨cubeModes.m237736,[input23]⟩,⟨cubeModes.m119638,[input24]⟩,⟨cubeModes.m80272,[input25]⟩,⟨cubeModes.m67150,[input26]⟩,⟨cubeModes.m180874,[input27]⟩,⟨cubeModes.m62776,[input28]⟩,⟨cubeModes.m23410,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span68770 : cubeModes.m68770.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span29404 : cubeModes.m29404.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span16282 : cubeModes.m16282.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span119800 : cubeModes.m119800.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span67312 : cubeModes.m67312.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span85780 : cubeModes.m85780.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span28918 : cubeModes.m28918.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span66826 : cubeModes.m66826.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span218782 : cubeModes.m218782.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span43822 : cubeModes.m43822.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span256690 : cubeModes.m256690.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span22681 : cubeModes.m22681.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span199828 : cubeModes.m199828.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span81730 : cubeModes.m81730.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span42364 : cubeModes.m42364.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span29242 : cubeModes.m29242.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span24868 : cubeModes.m24868.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span60589 : cubeModes.m60589.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span237736 : cubeModes.m237736.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span119638 : cubeModes.m119638.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span80272 : cubeModes.m80272.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span67150 : cubeModes.m67150.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span180874 : cubeModes.m180874.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span62776 : cubeModes.m62776.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span23410 : cubeModes.m23410.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows30
