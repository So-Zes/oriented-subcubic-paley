module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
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

namespace Seven.GateBits.cubeRows29

def input0 : Chunk := ⟨0,
      wordBlock 24 31 0x2d03332d53333502334e042e51946e59942e5a046e5a346e7057947067947296547467947626b187289d94881d94889d94e81d97289d98881da34b0aa83ae1a86acaab4b0ab83ae1b91a5cc0cd2ac1aca1c45ca1c45d61c5ad61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m31348.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 25 0x2c842e2d5ae134842e34e7944d081d4d5d61515d6159081d5a378a706b0a71e1aa760173762171863aca94ed549602339a3acaa83ca1b9019db9119cbab0f1c45654cc80eeccc0eacf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m126118.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 39 0x2d56b12d5a5c35aae14f478a5a36b15a3d2a62c173705ae1746aca7620f194ea5c94ed2a9a9d54a1115ca3219da86d54b83d61c0c1aac190eec4378acc579406346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173762171875a5c94ed54a83ca1b9019db9119cc45654cc80eeccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m69256.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 24 0x706654706794706b0a7296547297947467947601737626b187289d875a5c94889d94ed5497281d98881da11a5cab4b0ab9019dc0cd2ac1aca1c45654c45d61c5aca1cc5d61ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m12394.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 23 0xc20333ceb17128e79429aae12c842e34842e34e7943556b14d081d4d5d614e3d2a515d6153478a71e1aa75e1aa863aca98ea5c9a02339a3acaaab0f1ab219dc590eec7515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m157708.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 57 0x95eca59902359a9cd69b1ade9b2a589b5a5caf454baf540bb1119cb1519cb81448b83c56b9946eba046ebb20d9bb2448c6b6b1cda225cdc16bcec333d05654d063a5d463a5d46794d5a3a5d5e2250558990558d90a333210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11d20a32448a34448b900dec0c650c0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m262684.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 56 0xb151b4b880eeb930f1b9946eba046ebb0446bb3446bb40dabb4403c4d169c5e0eac636b1c8e794ccc613ccd169cd0333cd5333cda169cdd169ce0233cec333d0e1aad4668dd46794d4819dd4e1aa06256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec5434f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc919722059723859ab206a83d22ab40daab419ac43691c45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m262684.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 37 0x5089d0953330a033312046e12346e295ae12d942e36979436b6b14dad6151ad6152378a5b281d603b0a606b0a623b0a7231aa84ed5496c2339b5a5ca03ca1a05ca1a15ca1a9019da950f1c06654c0e654c4e15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m100846.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 41 0x9a82339ab2f19b1a5c9b4aca9b5a5ca15ca1a3289da3450aa83ce1a8650aa8658aa930f1a9619dab450aab458aab519cb834cab83ce1b9081db9105cb930f1c01654c0c12ac0e654c1906ec1a2a1c432a1c452a1c452e1c45ae1c480eec4d15cc4e0eac5a2e1c5aae1c5e0eacc5361cc842ecc881dccd15ccce15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m28675.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 60 0xb83656b83816b83c56b8540bb90235b91c60bb2448bb540bc01690c438d6c45754c4b159c5a0a8c5a2e1c5e16cc8e794c9e3a5cc570bcc881ecd9320cdc16bd1e3a5d463a5d46794d4e1acd4e794d5a3a5d5e1acd5e2250558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c690c19320cc816bccc16b ++
      wordBlock 24 5 0x9b5a5caf540bb1519cb3554bb81448⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m205822.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 58 0x9880ee9b3ada9b4ada9b5203a961b4ad5174b0654cb111b4b83226b83c66b91ce6bb30dabb4403bb544cc458d1c4c0eac4d169c8c1aac8e794cda169cda205d063a2d06794d0e1aad4e1aad4e794d5a205d5e1aa06256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998c6705a4c706a4c72917486bc9186bd519722059723859ab206a83d22a86d22ab40dac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m205822.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 59 0x9abcd6aa3d2aab450bb83ce1b8846eb90235b9081eb91c60b9946eba042ebb10debb2448bb540bc0cb18c1a128c2c333c438d6c4e0eac626b5c6b0f2c6b171c6b6b1cc570bcc5754cc5b0bcc6225cc881ecccb18cdc16bcdd16ccde225ce03330558990558d90a333210e46c2ab7b22ac7b23506b53507b54e0d2b519d6c51ed6c622b0862c8907601b57621b5875ad9988a5ea11ca0a11d20a32448b900deb910dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m87724.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 59 0xa96d22b83ce6b90c66b930f1b950f1b9946eba00eeba046ebb040dbb30dabb3446bb4403c226b1c29674c2c333c4a0e9c5a8c1c6b171cc5754ccc753cccb1accd169cce15ccd0233cdd169cde322ce023306256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m87724.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 38 0x4889d04e89d05089d09033309533312046e295ae12d942e35942e36b6b14ded2a4f281d51ad6152378a5b281d606b0a623b0a72317184ed5496c2339ac2339b4aca9b5a5ca03ca1a15ca1a9019dc05654c0e654c4e0ea29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m48358.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 36 0xab658ac5b2a1c5b2e1c5b36109433312146e35842e36e7944dcd2a4ddd614f081d604b0a7661aa9a82339b3acaa02ca1a930f1a9619dc4b0eec4d15cccd15c05289d0a433310946e29bae13526b14e4d2a53678a624b0a72d17386dd54989a5ca12ca1ab619dc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m35236.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 21 0x7067947626b1869d5487289d94e89d98881d98ea5ca83b0aa86acaa86b0aab4acab83ae1c1aca1c590eecccd2a05115c0a20f110c1aa3552334e342e745794⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m43984.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 29 0x2d53332ec3333502334e042e51946e59946e5a046e5a342e5a346e6226b162965470565470679487289d94889d94e81d94e89d97289d98881da34b0aa83ae1ab4b0ab83ae1b91a5cc1aca1c45d61c5ad61cc5d61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m30862.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 37 0xa0cd2aaa31aaaa3d2ab9946eba00eeba046ec226b1c29654c2c333c550f1c55173c620f1c62171c626b1c636b1c6b6b1cd0173cd0333cd5233cec23328e7942c842e34842e34e7944d081d4d5d61515d6159081d71e1aa75e1aa863aca9602339a02339a3acaaab0f1bab0f1c7515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m138754.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 40 0x9682339a9d549b3acaa1119ca8e0eaa8ed2aaa30f1aa3d2aab458ab834cab83ca1b83d61b880eeb8842eb9115cba00eeba046ec01654c0c1aac190eec1a2a1c226b1c29654c2c333c45794c4d15cc55173c5a2e1c5a361c636b1c6b6b1cc5361cc5654cc819dcd0173cd0333ce0333cec173cec233cec333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m66583.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 58 0x9902359a9d549abcd69b1a5eab458aaf515caf540baf554bb0554bb83ca1b9946eba00eebb10debb1448c4a0d9c4d16cc5a3a5cd0333cd8225cdc16bcec333d063a5d0e794d191acd46225d4819dd5e3a50558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b519d6c51ed6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c650c0c690c19320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m243730.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 53 0xa961b4b90c66b90ce6b990eeba046ebb040dbb1406bb30dac4d0e9c4d169c5d169c636b1c863a2cc8753ccd169cd0173cd8303cdc322cdd169ce0233cec333d0e15cd4819dd4e794d5e1aa06256908c8da08e8da1113b41153b429eae229eb222ec54335a40535e4054f48034f580353564c5998065998c6705a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m243730.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 40 0x71119c75089d85aae195aca1983ae1a0cd2aa1aca1a8c0eaa8ed2aaa30f1aa31aaaa3d2ab8846eb990eeb9942eb9946eba046ec226b1c2c333c556b1c620f1c63171c636b1c6b0f1c6b171cd0233cd0333ce0233cec17328e7942c842e34842e34e7944d081d4d5d61515d6171e1aa863aca960233aab0f1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m125632.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 57 0xab44caab50d9b90ca5ba346ebb10debb440bc1a3a5c296b0c4378ac4a159c5a2a5c5a361c626b5c6b171c6b6b1cc560bcc5754cc819dcc8616cc8656ccc650cd0333cd5333cd8225cd916ccdc16bcdc320cde16ccec3330558990558d90a333210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5ea11ca0a11d20a32448b900deb910dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m86266.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 51 0xba046ebb30dabb3406bb40dac1e322c2c333c452e1c4c0eac5a385c626b1c636b1cc8613cc8713ccc713ccc753ccd169cd0333cda205cdd303ce0173ce033306256906356908c8da08e8da1113b41153b429eb222ec4032ec54335a40535e4054f580353564c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m86266.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 35 0x75281db8942ece4233293ae135842e36a6b136e7944dcd2a4ddd614f081d52678a604b0a725173873aca9a82339b1a5ca02ca1a9619dc01654c4b0ee05289d0a433310946e29bae13526b14e4d2a53678a624b0a72d17386dd54989a5ca12ca1ab619dc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m73144.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 54 0x9b4a58a8ed2aab44caab454bb90235b9181eb91c60b91ca0b9946eba30f2bb2448bb540bc438d6c5a225c62171c636b1c6b0f2c6b6b1cc540bcc5754cc881eccc690cd5233cd9320cec233cec3330558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c622a48622b0862989062c8907601b5872ad9988a5e988adea11ca0a11d20a32448b900dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m81892.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 58 0xa3544cab519cb90ce6b91226b9946eba346ebb240dbb40dabb4403c0c0eac190eec1946ec19a66c1e322c226b1c29674c2c333c458d1c4c0eac5a8c1c5aae1c5e0eac63171c636b1c6b0f1cc5613cc5691cc5754cc819dcd0173cda169cec23306256906356908c8da08e8da1113b41153b429eae229eb222ec54335e4054f580353564c599806706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac43691⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m81892.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 57 0x988cee988d6b9abcd6af554bb0554bb3554bb81448b83c16b83c56b9005eb91670c01656c438d6c45794c4a690c5d16cc8c0eac8e0eac8e794c9e3a5cc570bcc881ecccb18cdc320cdd16cd46225d467940558990558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900dec0c650c0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m186868.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 54 0x9b3206af554cb151b4b90c66b91074b91ce6bb0446bb3406c5d0e9c8e1aac8e794cc5361cc5691cc8713ccc1aacd8303cdc322cdd203d0e15cd0e1aad46794d4e794d5e1aa06256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m186868.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 55 0x9b3a5eab454bb83c56b90235b908deba342eba346ebb10debb30dec1a128c2c333c438d6c4a690c5a3a5c63171c636b1c6b171cc570bcc5754cc881ecccb18cd0235ce0235cec173cec3330558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a11d20a34448b910dec0c650c0c690c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m68770.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m31348,[input0]⟩,⟨cubeModes.m126118,[input1]⟩,⟨cubeModes.m69256,[input2]⟩,⟨cubeModes.m12394,[input3]⟩,⟨cubeModes.m157708,[input4]⟩,⟨cubeModes.m262684,[input5]⟩,⟨cubeModes.m262684,[input6]⟩,⟨cubeModes.m100846,[input7]⟩,⟨cubeModes.m28675,[input8]⟩,⟨cubeModes.m205822,[input9]⟩,⟨cubeModes.m205822,[input10]⟩,⟨cubeModes.m87724,[input11]⟩,⟨cubeModes.m87724,[input12]⟩,⟨cubeModes.m48358,[input13]⟩,⟨cubeModes.m35236,[input14]⟩,⟨cubeModes.m43984,[input15]⟩,⟨cubeModes.m30862,[input16]⟩,⟨cubeModes.m138754,[input17]⟩,⟨cubeModes.m66583,[input18]⟩,⟨cubeModes.m243730,[input19]⟩,⟨cubeModes.m243730,[input20]⟩,⟨cubeModes.m125632,[input21]⟩,⟨cubeModes.m86266,[input22]⟩,⟨cubeModes.m86266,[input23]⟩,⟨cubeModes.m73144,[input24]⟩,⟨cubeModes.m81892,[input25]⟩,⟨cubeModes.m81892,[input26]⟩,⟨cubeModes.m186868,[input27]⟩,⟨cubeModes.m186868,[input28]⟩,⟨cubeModes.m68770,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span31348 : cubeModes.m31348.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span126118 : cubeModes.m126118.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span69256 : cubeModes.m69256.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span12394 : cubeModes.m12394.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span157708 : cubeModes.m157708.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span262684 : cubeModes.m262684.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span100846 : cubeModes.m100846.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span28675 : cubeModes.m28675.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span205822 : cubeModes.m205822.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span87724 : cubeModes.m87724.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span48358 : cubeModes.m48358.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span35236 : cubeModes.m35236.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span43984 : cubeModes.m43984.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span30862 : cubeModes.m30862.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span138754 : cubeModes.m138754.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span66583 : cubeModes.m66583.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span243730 : cubeModes.m243730.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span125632 : cubeModes.m125632.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span86266 : cubeModes.m86266.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span73144 : cubeModes.m73144.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span81892 : cubeModes.m81892.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span186868 : cubeModes.m186868.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span68770 : cubeModes.m68770.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows29
