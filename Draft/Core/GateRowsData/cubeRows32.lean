module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix01112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows32

def input0 : Chunk := ⟨1,
      wordBlock 24 54 0xc1a0e9c1a691c1e322c452e1c4b169c4c0eac5a691c5d169cc515ccc5333cc5613cc5754ccc173ccc233ccc303ccc322ccc713cce15ccd8226cd8303cd9226cdc203cdd16906256908c8da1113b41153b429eae22ec4032ec54335a40535e4054f48034f580353578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m27298.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 36 0x2d842e36a6b136e7944dcd2a51dd6152678a5b081d604b0a7251737661aa84dd549682339b1a5c9b3acaa02ca1a9619db930f1c01654c4b0eec4d15cccd15c05289d0a433310946e29bae13526b14e4d2a53678a624b0a72d17386dd54989a5ca12ca1ab619dc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m14176.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 55 0xb83c56b83ca1b9181ebb2448bb4448bb50d9bb540bc191acc4378ac438d6c4816bc5a171c5a225c5a688c5a6b5cc540bcc574bcc6225cc8656cc881eccc118ccc233ccc333ccc690cce15ccd916ccd93200558990a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b519d6c51ed6c622a48622b0862989062c8907621b5872ad9875ad9988a5ea11ca0a11d20a32448b900dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m22924.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 54 0xa8650ab8346eb83ca1b83d22b90446b90c66b91226b91c66b950f1bb240dbb4403c19674c1a385c45ae1c4c0eac5a885c5e0eacc5169cc5333cc5361cc8173cc819dcc842eccc1aaccc233ccc753cda169cde32206256906356908c8da1113b429eae229eb222ec54335a40535e4054f580353564c53578c5998c6706a4c7291747291b486bc9186bd519723859a92069ab206a83d22ab40daab419ac45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m22924.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 37 0x553330a346e10e89d2d56b135aae14f478a5a3d2a622171705ae1746aca7600ee7620f194ea5c9a9d54a1115ca86d54b83ca1b83d61b90173c0c1aac190eec4378acc5654cc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a875a5c94ed54b9119cccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m60832.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 35 0x706854729854729994746b8a94ea9d988c6e9a9c54a1105ca3209da3450aa8358aa83ce1a8650aab44cab83ce1c1906ec452e1c45361c5a2a1c5a361ccc12a2ab6f12d5b5c2d5b6151edaa5a36ca705b6176002e875b5c94ed9494edaaa86d94b90033c436cacc801d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m197398.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 38 0x729994746b8a94ea9d972a9d988c6e988cee9a9c54a3209da3450aa8650aab44caab458ab83ce1b9105cc0c12ac1a2a1c432a1c43361c452e1c45754c5a2a1c5a2e1cc53612ab6f12d5b5c2d5b6151edaa5a36ca5a36f1705b6176002e76003394ed9494edaaa86d94b90033cc801dcc802e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m79300.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 24 0x745aa1b86c54cc370a29aae12ab6f12d5b613556b14e3d2a51edaa53478a5a36ca5a36f1705b6172c17376002e869d5494ed9498ea5ca86d94ab219db90033c436cac590eecc801d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m39934.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 35 0x72999486b2b1948a9d948b9d94ea1d94ea9d972a9d988cee9a9c54a3209da3450aa8358aab450aab458ac0c12ac1906ec1a2a1c43361c452a1c5a361cc57542ab6f12d5b5c2d5b6151edaa5a36ca705b61760033875b5c94ed94a86d94b90033c436cacc801dcc802e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m26812.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 41 0x535d615996545a081d629a5c62cb0a705173705a5c70619d7061aa729a5c7461aa74689d76281d86baca872d61875ca1948233972ca19abaca9abae1a1146ea32ca1a830f1a831aaa8619da861aaa86d2aab4d2ab8346eb9046eb9142ec1a6b1c430eec436b1c4515cc45173c5a6b1cc515ccc5233cc8233ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m197722.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 46 0x5a081d62cb0a705a5c7061aa729a5c7461aa74681d74689d76089d76219d86baca86bd61872d61875d54875d61948233972ca19882339a9a5c9abae1a32ca1a34d2aa830f1a831aaa8619da861aaa86d2aab40eaab41aaab4d2ab8342eb8346eb910eec19654c1a6b1c430eec436b1c4515cc456b1c5a0f1c5a6b1cc515ccc5233cc8173cc8333ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m22762.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 29 0x62c0ea762ae186bd2a87533394eb0a972d619abd2aa11d54a320f1b831aac0c78ac1915cc1a19dc5a19dccc78a06346e08e89d1153332ab6b12d5ae151ed2a5a378a762171875a5c94ed54a83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m178768.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 27 0x7290ee74615c762ae186bd2a94eb0a972d61a1142ea320f1ab4173b831aac0c233c0c78ac1915cc5a19dcc50f1ccc78a1153332ab6b12d5ae151ed2a5a378a706b0a76217194ed54a83ca1b9119cc45654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m60670.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 26 0x4f56b162c0ea62c1aa74615c972d619abd2aa11d54a320f1a32171ab4173b831aab91d54c0c233c1919cc5a19dcc50f106346e08e89d1153332ab6b151ed2a706b0a760173b9019dc45654cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m21304.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 26 0x74615c762ae1972d61a11d54a320f1a34173b831aab91d54c0c78ac1915cc1919cc5a19dcc50f1ccc78a06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a762171875a5cc45654cc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m8182.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 42 0x51ed545a081d705173705a5c70619d706a5c72919c7461aa74689d76089d872d61875ae1875d54948233972ca19a9a5c9abaca9abae1a1146ea32ca1a34d2aa83d2aa8619da861aaa86d2aab40eaab4d2ab8342eb8346eb900eeb9046ec19654c1a6b1c430eec45173c456b1c5a6b1cc515ccc5333cc8173cc8333ccc233⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m197236.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 26 0xc06654cc515ccc53333517944da81d62089d76b1aa975ca198cacaa1046ecc3171cd915c29aae13556b14e3d2a53478a72c173869d5498ea5c2eb42e35579472c1aa97523398eacaab20f1c5915c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m39772.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 43 0x62cb0a706a5c72915c72919c729a5c74681d74689d76089d76281d86baca872d61875ae1875d54948233972ca19882339a9a5c9abae1a1146ea34d2aa830f1a831aaa8619da86d2aab41aaab4d2ab8342eb8346eb900eeb9046eb9142ec19654c1a6b1c430eec436b1c4515cc45173cc515ccc5233cc8173cc8333ccc233ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m20818.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 38 0x58e81d786aca955ca1ac3d61d457940a033312046e12346e2d942e36979436b6b14dad6151ad615b281d606b0a623b0a7201737231aa84ed54874aca9b4aca9b5a5ca03ca1a05ca1a9019da950f1c480eec4c0eac4e15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m275590.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 35 0x43289d47289d663aca686b0a6a31aa7a30f17a3aca834b0a8ac333a43d61a45d61ad515cad5d61b06d54b15d61c86794c8c1aad06794d0e794d4e7942556b125aae126b6b149ed2a4a3d2a4b478a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m380566.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 18 0x35942e4f281d5b281d623b0a96c2339ac233a03ca1a15ca1b950f1c05654c0e654cce15c29aae14e3d2a53478a72c17398ea5cc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m41581.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01112.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 43 0x3554334e382e620b3398e21da10c9dac3d61b86654c0889dcc3b0ad4579404e89d05089d0953330a033312046e12346e2d942e35942e36b6b14ded2a51ad615b281d623b0a7631aa84ed54874aca96c2339b5a5ca03ca1a15ca1a9119cb950f1c05654c4c0eac4e15ccce15c29aae13556b14e3d2a53478a869d5498ea5cc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m218728.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 38 0x955ca198e21dc2033305089d0953330a033312046e12346e2d942e35942e4f281d5b281d606b0a623b0a7201737631aa84ed549ac2339b4acaa03ca1a15ca1a9119ca9519cb950f1c06654c0e654c480eec4c0eacce15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m100630.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 60 0x96e3b5972c88972c9d98846e9a9ad69b2a489b4acaa863a5ab4d0baf515cb1119cb15173b15d61b830cab918debb10debb2448bb540bc06654c0e654c42688c438d6c5a6a5c5e16cc86794cc8816ccc310ccc318cd9320d0e794d1e3a5d46794d4e794d5a3a5d5e1acd5e3a50558d90a33b210e56c2ab7b22ac7b23507b54e0d6b51ed6c622b0862989062c8907601b57621b5875ad9988adea11d20a32448a34448b900dec0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m205606.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 58 0x96e38596e3b498846e9b3ada9b42039b4adaa9319aad515cad5d61af554cb1119cb15d61b830cab838d1b91474bb040dbb240dbb30dabb4403c458d1c4d15cc5e0eac8c1aaccc813cce15ccd8303cda169cda205cdd169d46794d4819dd4e794d5a385d5e3a206256906356908c8da08e8da1113b429eb222ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c7291b486bd519723859a9206a83d22a86d22ab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m205606.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 39 0x4e89d05089d0953330a033310846e12346e35942e36979436b6b14dad614ded2a4f281d603b0a606b0a623b0a7201737221719ac2339b4aca9b5a5ca03ca1a05ca1a15ca1a9019da9119cc05654c06654c0e654c480eec4c0ea29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m48142.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 20 0x706794869d5487289d98881d98ea5ca11a5cab219dab4b0ac0cd2ac1aca1c45d61c590eecccd2a05115c0a20f110c1aa3552334e342e745794cc3d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m43768.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 29 0x8e1aa10e1aa11119c11519c2ac3332d53333502334e042e59946e5a346e6226b170579472979474678a7626b187289d94889d94e89d98881da11a5ca83ae1a86b0aab4b0ab83ae1c0cd2ac43d61c5ad61cc5d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m30646.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 39 0x96c2339b4acaa1145ca15ca1a3219da32c9da83d61a8ed2aa9019daa31aaaa3d2aab40caab418ab83d61b9041db9145cb950f1ba00eeba042eba30f1c06654c0c1aac0c32ac1966ec226b1c2c333c430cac45794c480eec55173c5a0e1c626b1c6b171c6b6b1cc5154cc5654cc5794cc821dcc822e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m79489.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 58 0x9abad69b2a489b4acaab4d18af515caf540bb15d61b3554bb9145eb9942eba346ebb20d9bb540bc4e0eac5a6a5c6b6b1c8e794c9e1accc832bcd5333cd916ccec233d05794d06654d0e794d46225d4e1acd4e794d5e2250558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862c8907601b57621b5872ad9875ad9988a5ea11ca0a32448b910dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m256636.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m27298,[input0]⟩,⟨cubeModes.m14176,[input1]⟩,⟨cubeModes.m22924,[input2]⟩,⟨cubeModes.m22924,[input3]⟩,⟨cubeModes.m60832,[input4]⟩,⟨cubeModes.m197398,[input5]⟩,⟨cubeModes.m79300,[input6]⟩,⟨cubeModes.m39934,[input7]⟩,⟨cubeModes.m26812,[input8]⟩,⟨cubeModes.m197722,[input9]⟩,⟨cubeModes.m22762,[input10]⟩,⟨cubeModes.m178768,[input11]⟩,⟨cubeModes.m60670,[input12]⟩,⟨cubeModes.m21304,[input13]⟩,⟨cubeModes.m8182,[input14]⟩,⟨cubeModes.m197236,[input15]⟩,⟨cubeModes.m39772,[input16]⟩,⟨cubeModes.m20818,[input17]⟩,⟨cubeModes.m275590,[input18]⟩,⟨cubeModes.m380566,[input19]⟩,⟨cubeModes.m41581,[input20]⟩,⟨cubeModes.m218728,[input21]⟩,⟨cubeModes.m100630,[input22]⟩,⟨cubeModes.m205606,[input23]⟩,⟨cubeModes.m205606,[input24]⟩,⟨cubeModes.m48142,[input25]⟩,⟨cubeModes.m43768,[input26]⟩,⟨cubeModes.m30646,[input27]⟩,⟨cubeModes.m79489,[input28]⟩,⟨cubeModes.m256636,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span27298 : cubeModes.m27298.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span14176 : cubeModes.m14176.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span22924 : cubeModes.m22924.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span60832 : cubeModes.m60832.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span197398 : cubeModes.m197398.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span79300 : cubeModes.m79300.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span39934 : cubeModes.m39934.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span26812 : cubeModes.m26812.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span197722 : cubeModes.m197722.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span22762 : cubeModes.m22762.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span178768 : cubeModes.m178768.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span60670 : cubeModes.m60670.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span21304 : cubeModes.m21304.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span8182 : cubeModes.m8182.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span197236 : cubeModes.m197236.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span39772 : cubeModes.m39772.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span20818 : cubeModes.m20818.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span275590 : cubeModes.m275590.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span380566 : cubeModes.m380566.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span41581 : cubeModes.m41581.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span218728 : cubeModes.m218728.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span100630 : cubeModes.m100630.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span205606 : cubeModes.m205606.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span48142 : cubeModes.m48142.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span43768 : cubeModes.m43768.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span30646 : cubeModes.m30646.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span79489 : cubeModes.m79489.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span256636 : cubeModes.m256636.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows32
