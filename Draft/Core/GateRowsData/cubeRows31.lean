module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows31

def input0 : Chunk := ⟨0,
      wordBlock 24 30 0x2ecaca599794972d61a93ca1c4d6545a36b162c173746aca7600ee94ea5ca1115ca3219db83d61b90173c0c1aac190eecc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173875a5c94ed54a83ca1c45654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m10288.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 43 0xa55ca1a55d61a7515ca8658aa950f1ab44caab458aab4d2aad5d61af515cb05d61b06d54b1119cb15d61b3519cb830f1b8342eb8346eb834cab900eec06654c0c333c0e654c432a1c432e1c43361c436b1c45361c4e15cc5a2e1c5a6b1c8e794c9e0eacc5333cc5754ccc233cce15cd0e654d4678ad4819dd4e19dd4e794d5e1aa⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m197155.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 43 0x6a31aa6a3b0a7ab0f182c333834b0a8f4b0aa43d61a45d61a7515cad5173ad5d61af515cb05d61b06d54b1115cc8c1aac8e19dd05794d0678ad0e19dd0e654d0e794d1e1aad46794d4e19dd4e7942556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m374302.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0x9b5a5c9b5ad9ab50d9ac5d61af515cb0554bb83c56b9946eba040bba30eebb2448c5e16cc6b171c8e1acc9e1accc560bcc570bcc574bcc812bcc8616ccc710cce15ccd5173cde16cd4e1acd4e794d5e1acd5e2250558990558d90a333210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b5872ad9875ad9988a5e988adea11d20a32448a34448b910dec0c650c0c690c19320c1a320cc816bccc16b ++
      wordBlock 24 3 0x9abcd69b2a589b4a58⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m256204.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 60 0x9992269abaca9b4adaad5174ad5d61af554cb151b4b3554cb8346eb8846eb900eeb90c66b91c66b9946eba30f1ba346ec0e654c2c303c4c0dac636b1c8e1aacc5333cc5613cc8713ccc333ce0233d0678dd0e794d1e3a2d463a2d4678dd4819dd4e1aad5e3a206256906356908c8da08e8da1113b41153b429eae22ec54335e4054f48034f580353578c5998c6706a4c7291747291b486bc919723859ab206a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m256204.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 37 0x5089d0a033312046e12346e2a97942d942e35942e36b6b14ded2a4f281d51ad6152378a5b281d606b0a623b0a7201737221717231aa7631aa84ed54874aca96c2339ac2339b4aca9b5a5ca03ca1a15ca1a950f1ab519cb950f1c05654c0665429aae13556b14e3d2a53478a869d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m216838.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 37 0x5089d0a033312346e2a979435942e36979436b6b14dad614ded2a51ad6152378a5b281d606b0a623b0a7631aa84ed54874aca9b4acaa03ca1a05ca1a15ca1a9519cb950f1c05654c06654c480eec4e15ccce15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m98740.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 59 0xa86d2aab4d10b0554bb81448b8346eb83c56b91070b91c60bb50d9bb540bc19688c1a688c4b159c5a2e1c5a688c5e16cc9e0eacc4320cc5333cc560bcc570bcd916ccde225d06654d46225d463a5d46794d4819dd5a225d5e2250558990558d90a33320a33b210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a32448a34448c0c650c0c690c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m203716.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 58 0xb1519cb8346eb83ce6b8544cb9144cb930dabb30dabb4403c480eec4d169c4e0eac8e1aac8e794cc5333cc6322ccc322ccd169cd8226cd8303cda169cdc203cdd303d06654d4678dd4819dd4e1aad4e794d5e1aad5e38506256906356908c8da08e8da1113b41153b42ec4032ec54335a4054f48034f580353578c5998065998c6705a4c706a4c7291747291b486bd51972205972385a83d22a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m203716.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 60 0xb3519cb8346eb83c16b83cd6b8540bb90235b91070b91c60bb20d9bb2448bb4448c438d6c5a171c5a688c5a690c5a6b5c5e16cc9e0eacc515ccc5233cc5361cc881eccc118cd9320d0e15cd0e654d46225d463a5d4678ad4e1acd5a3a5d5e1acd5e2250558990558d90a33320a33b210e46c10e56c2ab7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907621b5872ad9875ad9988a5ea11ca0a11d20a32448a34448c0c650c1a320ccc16b ++
      wordBlock 24 6 0x9b5a5c9b5ad9ac540bac5d61af515caf554b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m199342.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 59 0x9ac2339b4aca9b5a5cac5d13ad5174ad5d61af554cb830eeb8346eb83cd1b900eeb9081db9144cb91c66bb4403bb5444c1e322c5a2e1c5a361cc5174cc8173cc8333ccc12acda169d0664cd4678dd4e1aad4e794d5a385d5e38506256906356908c8da08e8da1113b41153b429eb222ec4032ec54335a4054f480353564c53578c5998065998c6706a4c7291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab40dac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m199342.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 60 0x9b4a58a8658aab50d9b83cd6b8846eb90235b90c25b91c60b9946eba040bba30eeba342ebb2448c432e1c5a690c5e16cc636b1c6b0f2cc560bcc570bcc574bcc5b0bcc8225cc8816cc881eccc118cce15ccd0225cd9320cec3330558990558d90a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5ea11d20a32448a34448b900deb910dec0c650c0c690c1a320cc816bccc16b ++
      wordBlock 24 1 0x9a9a60⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m81244.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 60 0xab4d22b83cd1b90226b9081db90ce6b9144cb990eeba30eeba346ebb2405bb240dbb5444c19a66c458d1c4e15cc630f1c63171c636b1c6b171cc5174cc8173cc8333cc842ecc8713ccc233ccc322ccc713ccc753cccb1acd5174cd5333cda205cde32206256906356908c8da1113b41153b429eae229eb222ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519723859a92069ab206a83d22ab40dac45691c5a0e9c5a169 ++
      wordBlock 24 5 0x9abaca9ac2339b42039b4adaaa3d2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m81244.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 36 0x4e89d05089d0953330a033312046e12346e295ae12d942e35942e36b6b14f281d51ad6152378a5b281d603b0a7201737631aa84ed54874aca96c2339ac2339b4acaa05ca1b950f1c06654c480eecce15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m41878.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0xbb440bbb50d9bb540bc1a128c1a688c436b1c456b1c5a2a5c5a2e1c5a688c5a690c5a6b5c5aae1cc4320cc516ccc5333cc540bcc5754cc6225cc881eccc320ccc333ccc56bccc710cce15ccd816bcd8225cd916ccd9320cdc16b0558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c650c0c690c19320ccc16b ++
      wordBlock 24 3 0xa9619db91448bb2448⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m28756.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 55 0xa9619db8346eb838d1b9081db9144cb930f1bb240dbb30dabb4403c1a691c1a6b1c4e0eacc5174cc5361cc574ccc6322cc8173cc8613ccc322ccc333cccb1acd8303cdc203cdd16906256908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m28756.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 41 0x6630ee66b1716a31aa6a3aca6ab0f17ab0f182c333834b0a8ac3338b4aca8ec3338f4b0aa45d61a55173ac5d54ad5d61af515cb1519cb3515cc8e0eac8e19dc8e794d0678ad0e1aad0e654d4678ad467942556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54b7219dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m355348.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 56 0x9902359a9a609abae19abcd6ab458aab4d10ab4d20ac540bb0554bb830eeb83ca1b83d61b9946eba346ec45794c5a6b5c6b0f2c6b6b1c9e1accc5654cc570bcc574bccc118ce0333cec333d0e15cd46225d463a5d46794d5e1ac0558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a11d20a34448c0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m237250.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 58 0x9abaca9abd51aa31aaaa3d2aaf515caf554cb151b4b3554cb83c91b9144cb91c26b91c66b91ce6b990eeb9942eb9946eba040dba30f1ba346ec0c713c19654c2c303c43226c452e1c45361c636b1c6b171c8e1aac8e794c9e3a2ccc173ccc613ccc713cd515cce0233d4668dd4678dd4e1aad4e79406356908e8da1153b429eae229eb222ec4032ec54335e40553578c5998065998c6706a4c7291747291b486bc9186bd51972385a86d22ab40da⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m237250.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 41 0x58881d611a5c715a5c845ca1845d61855ca185aae185ad6195aca1983acaa1aca1a9ed2aaa3d2ab8846eb9942eb9946eba346ec29654c55173c556b1c630eec63171c636b1c6b6b1cd5333cec33328e7942c842e34e7944d5d61515d6159081d75e1aa863aca9602339a02339a3acaaab0f1bab0f1c7515ccf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m119152.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 58 0x9b5a5cb15d61b3519cb8346eb83c56b83ca1b91070b91ca0bb2448bb440bc4816bc5a361c5a688c5e16cc8e794c9e1acc9e3a5cc560bcc5654cc570bcc574bcc6225ccc118ccc650ccc690cda320d46225d4819dd5a225d5a3a50558990a33320a33b210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m197884.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 60 0xb83ca1b9046eb90ce6b9144cb91c26bb240dbb40dabb4403bb5403c0c322c0e654c19654c1a0e9c1a68dc1e322c9e302cc5333cc5691ccc233ccc322ccc333ccc613cd9226cda169d0e15cd0e1aad4819dd4e794d5e1aad5e3a206256906356908c8da08e8da1113b429eae229eb222ec54335e4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac45691c5a0e9c5a169 ++
      wordBlock 24 1 0xb8346e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m197884.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 54 0xab4d10b91ca0ba30eeba30f2bb2448bb50d9bb540bc1a650c480dec5a690c5e16cc626b5c6b0f2c6b171cc5361cc560bcc5654cc570bcc812bccc710cd5173cd9320cde16ccec3330558990558d90a333210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900deb910dec0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m79786.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 54 0xa3544cb83ca1b8846eb90ce6b9144cb91c26ba30f1ba346ebb240dbb4403c0c322c1e322c29654c4c0eac5a361c5e0eac6b171cc5333cc819dcc8613cc8713cce15ccd515ccda205ce0173ce023306256906356908e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c5998065998c6705a4c706a4c7291747291b486bc9186bd519723859ab206a83d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m79786.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 41 0x975ca1b86c54cc370a2d942e35942e3697944f281d52378a5b281d606b0a623b0a72217172b1717631aa84ed54874aca96c2339ac2339b5a5ca03ca1a05ca1a15ca1a9019da9519cab519cb950f1c05654c06654c0e654c480eec4e0eacce15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m40420.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 56 0xb15173b81448b830eeb83c56b83ca1b91070bb040bbb1448bb30dec1a128c1a648c4d16cc5a0a8c5d16cc8e794cc4320cc560bcc570bccc118cdc16bcdc320cdd16cd0e15cd1e3a5d46225d463a5d5a3a5d5e1acd5e2250558990558d90a33320a33b210e56c2ab7b23506b53507b54e0d2b4e0d6b51ed6c622a4862989062c8907621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b910dec0c650c19320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m184762.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 53 0xb0654cb151b4b830f1b9144cb91c26b91ce6c0c322c1a68dc5a361c5d169cc5169cc5174cc8713ccc173ccc233ccc322ccc613ccd169cd8303d063a2d0e19dd4678dd4819dd4e1aad5e3a206256906356908c8da08e8da1153b429eae229eb222ec54335e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc919722059723859a9206a83d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m184762.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 56 0xa9619dab4d10b81448b880eeb90ca5ba346ebb040bbb10debb30dec2c690c5a688c6b171cc4320cc515ccc560bcc5754cc5794cc812bcc8656ccc650cd0225cd5233cd5333cdc16bcdc320ce0173cec233cec3330558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b5872ad9875ad9988a5ea11ca0a11d20a32448b900dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m66664.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 52 0xa9619db880eeba040dba046eba30f1bb040dbb30dabb3406c452e1c4b169c5a691c626b1cc515ccc5654ccc322ccc613cd0226cd515ccdc303cdd169ce0173ce023306256908c8da1113b41153b429eae229eb222ec4032ec54335e4054f480353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859a9206a83d22a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m66664.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 50 0xab44cab91d20bb10debb540bc1a650c436b1c452a1c4a159c4b0eec4b159c5a2e1c5a688cc4320cc560bcc570bcc5754ccc333ccc650cd9320cdc16bcde16ccde2250558d90a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m27298.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m10288,[input0]⟩,⟨cubeModes.m197155,[input1]⟩,⟨cubeModes.m374302,[input2]⟩,⟨cubeModes.m256204,[input3]⟩,⟨cubeModes.m256204,[input4]⟩,⟨cubeModes.m216838,[input5]⟩,⟨cubeModes.m98740,[input6]⟩,⟨cubeModes.m203716,[input7]⟩,⟨cubeModes.m203716,[input8]⟩,⟨cubeModes.m199342,[input9]⟩,⟨cubeModes.m199342,[input10]⟩,⟨cubeModes.m81244,[input11]⟩,⟨cubeModes.m81244,[input12]⟩,⟨cubeModes.m41878,[input13]⟩,⟨cubeModes.m28756,[input14]⟩,⟨cubeModes.m28756,[input15]⟩,⟨cubeModes.m355348,[input16]⟩,⟨cubeModes.m237250,[input17]⟩,⟨cubeModes.m237250,[input18]⟩,⟨cubeModes.m119152,[input19]⟩,⟨cubeModes.m197884,[input20]⟩,⟨cubeModes.m197884,[input21]⟩,⟨cubeModes.m79786,[input22]⟩,⟨cubeModes.m79786,[input23]⟩,⟨cubeModes.m40420,[input24]⟩,⟨cubeModes.m184762,[input25]⟩,⟨cubeModes.m184762,[input26]⟩,⟨cubeModes.m66664,[input27]⟩,⟨cubeModes.m66664,[input28]⟩,⟨cubeModes.m27298,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span10288 : cubeModes.m10288.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span197155 : cubeModes.m197155.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span374302 : cubeModes.m374302.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span256204 : cubeModes.m256204.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span216838 : cubeModes.m216838.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span98740 : cubeModes.m98740.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span203716 : cubeModes.m203716.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span199342 : cubeModes.m199342.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span81244 : cubeModes.m81244.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span41878 : cubeModes.m41878.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span28756 : cubeModes.m28756.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span355348 : cubeModes.m355348.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span237250 : cubeModes.m237250.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span119152 : cubeModes.m119152.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span197884 : cubeModes.m197884.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span79786 : cubeModes.m79786.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span40420 : cubeModes.m40420.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span184762 : cubeModes.m184762.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span66664 : cubeModes.m66664.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span27298 : cubeModes.m27298.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows31
