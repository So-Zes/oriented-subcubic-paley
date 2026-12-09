module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix01112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows42

def input0 : Chunk := ⟨0,
      wordBlock 24 29 0x11119c11519c2ac3332ec33335023351946e59942e5a042e5a046e62965470678a70679472979474678a7626b187289d94889d94e81d98881da11a5cab4acab83acab91a5cc1aca1c45d54c45d61c5aca1cc5d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m188086.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 28 0xb9081dcc842ecc881d0a30f110e19d10e1aa11517311519c2d53332ec2332ec33335023359946e5a042e72979474678a7467947626b194889d94e81d97289dab4b0ab83acab91a5cc45ca1c5ad61cc5d61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m69988.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 32 0x2d53333502334e042e59946e5a346e6226b162965470579470665470678a7297947626b187289d94881d94e89d98881da11a5ca34b0aa83ae1a83b0aa86acaab4acab83ae1b91a5cc0cd2ac1aca1c43d61c45d61c5aca1c5ad61cc5d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m30622.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 20 0x7626b1a86b0aab4b0ab83acab91a5cc09654c43d61c5ad61cc5d540521710a40ea0a41aa10919c2ed2332ed33359b42e59b46e72d79497681d97689d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m17500.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 19 0xc55173c6b6b1cd5233cd5333ce0173ce0333cec23328e79434842e34e7944d081d4d5d61515d6171e1aa863aca9602339a3acaaab0f1c7515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m118831.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 37 0x75089d77289d983aca991a5ca1aca1a8ed2aa9ed2aaa30f1b8846eb9942eba30eeba342eba346ec226b1c2c333c55173c630eecd5233cd5333ce0173cec23328e7942c842e34842e34e7944d081d4d5d61515d6159081d71e1aa75e1aa863aca9602339a3acaaab0f1c7515ccf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m295978.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 37 0x711a5c855d6195aca1991a5ca1aca1aa3d2ab8842eb8846eb990eeb9942eba00eeba042ec226b1c29654c2c333c55173c556b1c62171c630eec6b171c6b6b1cd0173cd5233ce0233cec173cec23328e79434842e34e7944d081d515d6171e1aa863aca9602339a3acabab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m138514.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 54 0x9b1adea86d25ab440bab454baf554bb3519cb3554bb9946ebb040bbb1448c2c670c6b6b1cd5333cd8225cdc16bcdd16ccec173cec332d05654d1e1acd46225d5e1ac0558990a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900deb910dec0c650c0c690c1a320cc816b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m243490.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 51 0xb880eeba30f1bb0446bb30dabb3406c636b1c6b0f1cc5691cc819dccd15cccd169cd0173cd8226cd8303cdd203d0e15cd0e1aad4678dd4819dd5e38506256908e8da1113b41153b429eae229eb222ec4032ec54335e4054f48034f580353578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m243490.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 43 0x855ca185aae185ad6195aca1a1946ea1aca1a8cd2aa9ed2aaa30f1b880eeb8842eb8846eb990eeb9942eba046eba30f1c226b1c29654c62171c630eec630f1c636b1cd0173cd0233cd0333ce0233cec173cec33328e7942c842e34842e34e7944d5d61515d6159081d71e1aa75e1aa863aca9602339a3acaaab0f1c7515ccf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m125392.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 55 0x972688972a58972b189a9c909ab2319ab2329ab332a9ed2aaa3d2aab454baf554bb9942eb9946cba342eba346ec556b1c6b0f1c6b6b1c9e3a5cc881ecd5171cd5173cd5233ce0333cec332d0678ad0e794d1e3a5d462250558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5ea11ca0a11d20a34448b910dec0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m239116.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 54 0x77219d772881991a669ab302a34543a9e1aaad5174ad5d61b35543b880eeb9081db910f4b91226ba30eec1a0e9c226b1c43322c458d1c630eecc819dccc16acd5173ce0233d0e15cd0e654d1e3a2d4668dd4e1aad4e79406356908e8da1153b429eae229eb222ec4032ec54335e4054f580353578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m239116.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 39 0x74e89d75089d77289d855d6195aca1983ae1a0cd2aa9ed2aaa30eeb8846eb990eeb9942eb9946eba342eba346ec29654c55173c556b1c63171c636b1c6b171c6b6b1cd5333ce0233ce0333cec233cec33328e7942c842e4d081d4d5d61515d6171e1aa9602339a02339a3acaaab0f1bab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m121018.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 57 0xa8ed2aab454bb91ca0b91d20b9942eb9946eba30f2ba342eba346ebb2448bb540bc1a325c2c333c4378ac438d6c4c16bc5a3a5c630f1c6b0f1cc5654cc881eccc16accc690cd0233cd5333cd9320cec233cec3320558990a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b5872ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c19320cc816b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m81652.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 59 0xaa30f1ab4303b83ca1b83d22b900ddb90173b99444ba30eebb40dabb4403bb5403c06322c0c1aac0c693c190eec19444c2268dc29674c2c333c4e15cc630eec636b1c6b0f1cc5691cc819dcc881dcd5233cda205cde32206256906356908c8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m81652.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 54 0x9b1adea960f2af554bb06d54b15173b3554bb8340ab83ca1b930f2bb1448c01656c43696c4a690c4d0d9c5d16bc8c1aac9e3a5cc881eccc690ccd16ccd8225cdc320d05794d0678ad1e3a5d46225d5e1ac0558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862c8907621b5872ad9988a5e988adea11ca0a11d20a34448b900deb910dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m186628.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 24 58 0xad5174ad5d61af5543b15174b91174b930dab930f1bb040dbb0446bb3446c1a885c4d15cc4d691c5d0e9c8e1aac8e794cc5654cc5691ccc16acccb1acd8205cdc203cdd203d19384d4668dd4e79406256906356908c8da08e8da1153b429eae229eb222ec4032ec54335a40535e4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a86d22ab40daab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m186628.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 57 0x9b1adea86d54a940f2ab454bb9081db9946eba042bba042eba046ebb040bbb10debb30d9bb30dec1a3a5c45794c4a159c5a0e8c6b0f1c6b0f2c6b6b1cc5654cc842ecc881ecccb18ccd16ccd0333cd5233cdc16bcec173cec3320558990558d90a33320a33b210e46c10e56c2ab7b23506b53507b54e0d2b519d6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a32448b910dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m68530.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 56 0x9abd51a96d22b91174b9942eb99444ba00eebb040dbb0446bb144cbb3446c4b0eec4d15cc5a8c1c626b1c636b1cc819dcc842ecccb1accd169cd0173cd0333cdc322cdd303ce0173ce0233cec233cec30206256908c8da1113b41153b429eae229eb222ec4032ec54335e4054f480353578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m68530.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 59 0x9ab332a86d25a960f2b9181eb91ca0b91d20bb040bbb2448bb440bbb50d9bb540bc01656c05654c19a60c43696c4378ac438d6c4816bc4a690c4b159c5a225c5a3a5cc5221cc5654cc881eccc650ccc690cd8225cd9320cdc320cde16c0558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907621b5872ad9875ad9988a5e988adea11d20a32448a34448b910dec0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m29164.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 60 0xa15ca1a3444aa9619da961b4ab4543b83d22b83d61b930f1b950f1bb3446bb40dabb4403c03691c0e654c1a0e9c43322c480eec5a885c5a8c1cc554ccc6322cc819dccd15cccd169cd8303cda169cdd303cde20506256906356908c8da08e8da1113b429eae229eb222ec4032ec54335a4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m29164.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 38 0x4e478a53664a86d23386d6b186dc9497619d98942e98946ea1219da12d21ab60ddc090ee2d842e36e7944ddd615b081d604b0a7661aa9682339a82339b3acab930f105289d0a433310946e29bae14e4d2a53678a624b0a72d17186dd54989a5ca12ca1ab619cab619dc09654c5b0eac5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m16042.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 31 0x2ec3333502334e042e51946e59942e59946e5a046e6226b170665470678a7067947296547297947467947626b187289d94881d97281d98881da11a5ca83acaa83ae1ab4acab83acab91a5cc0cd2ac45ca1c45d61c5aca1c5ad61cc5d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m11668.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 23 0x6346e08e89d1153332ab6b12d5ae134e7944d081d51ed2a5a378a706b0a71e1aa75e1aa760173762171863aca875a5c94ed549a0233a83ca1b9019dc45654cc80eecf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m119560.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 36 0x872a5d948d6e95ad61a1942ec2c2330552330a342e35aae15a3d2a6220f162217162c173705ae1746aca94ea5c94ed2aa1115ca3219db83d61c0c1aac190eecc579406346e08e89d1153332ab6b151ed2a5a378a706b0a76017394ed54a83ca1b9019dc45654cc80eeccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m67072.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 39 0x74e89d95aca1991a5ca1aca1a8cd2aa9ed2aaa31aaaa3d2ab880eeb8842eb990eeb9942eb9946eba00eeba046eba30f1c226b1c29654c55173c620f1c630eec63171c6b0f1c6b6b1cd0173cd5233ce0233cec173cec23328e79434842e34e7944d081d4d5d61515d6159081d75e1aa863aca9a3aca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m138028.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 53 0x9902339902359a9cd69b1a5caf5159af554bb3554bb81448b83c56b9105eba046ebb10dec4a0d9cc4320cc5754cd5233cdc16bcec333d1e3a5d46225d463a5d4678ad4819d0558990a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b910dec0c650c0c690c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m243004.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 52 0xb151b4b90c66b90ce6b910f4b990eeba00eeba046ebb040dbb144cc4d15cc636b1cc8753ccc613cd0226ce0173ce0233cec333d0e15cd0e654d4668dd46794d4819d06256908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m243004.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 55 0x9b4a58ab450bb83ce1b90235b91c60b9946eba30f2ba342eba346ebb2448bb540bc438d6c5a2a5cc570bcc5754cc881eccc42bccc710cce16ccd916ccd9320cde225ce0333cec233cec3330558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9988a5e988adea11d20a32448b900dec0c650c0c690c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m81166.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 59 0x9ac233b90c26b90c66b90ce6b91ce6b99444ba30f1ba342eba346ebb240dbb4403bb544cc0cb1ac226b1c29674c5a8c1c6268dc630eecc5321cc5713cc5754cc8613cc8753ccc753ccc813cd5173cde205cec17306256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a9206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m81166.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m188086,[input0]⟩,⟨cubeModes.m69988,[input1]⟩,⟨cubeModes.m30622,[input2]⟩,⟨cubeModes.m17500,[input3]⟩,⟨cubeModes.m118831,[input4]⟩,⟨cubeModes.m295978,[input5]⟩,⟨cubeModes.m138514,[input6]⟩,⟨cubeModes.m243490,[input7]⟩,⟨cubeModes.m243490,[input8]⟩,⟨cubeModes.m125392,[input9]⟩,⟨cubeModes.m239116,[input10]⟩,⟨cubeModes.m239116,[input11]⟩,⟨cubeModes.m121018,[input12]⟩,⟨cubeModes.m81652,[input13]⟩,⟨cubeModes.m81652,[input14]⟩,⟨cubeModes.m186628,[input15]⟩,⟨cubeModes.m186628,[input16]⟩,⟨cubeModes.m68530,[input17]⟩,⟨cubeModes.m68530,[input18]⟩,⟨cubeModes.m29164,[input19]⟩,⟨cubeModes.m29164,[input20]⟩,⟨cubeModes.m16042,[input21]⟩,⟨cubeModes.m11668,[input22]⟩,⟨cubeModes.m119560,[input23]⟩,⟨cubeModes.m67072,[input24]⟩,⟨cubeModes.m138028,[input25]⟩,⟨cubeModes.m243004,[input26]⟩,⟨cubeModes.m243004,[input27]⟩,⟨cubeModes.m81166,[input28]⟩,⟨cubeModes.m81166,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span188086 : cubeModes.m188086.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span69988 : cubeModes.m69988.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span30622 : cubeModes.m30622.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span17500 : cubeModes.m17500.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span118831 : cubeModes.m118831.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span295978 : cubeModes.m295978.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span138514 : cubeModes.m138514.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span243490 : cubeModes.m243490.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span125392 : cubeModes.m125392.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span239116 : cubeModes.m239116.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span121018 : cubeModes.m121018.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span81652 : cubeModes.m81652.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span186628 : cubeModes.m186628.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span68530 : cubeModes.m68530.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span29164 : cubeModes.m29164.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span16042 : cubeModes.m16042.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span11668 : cubeModes.m11668.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span119560 : cubeModes.m119560.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span67072 : cubeModes.m67072.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span138028 : cubeModes.m138028.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span243004 : cubeModes.m243004.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span81166 : cubeModes.m81166.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.cubeRows42
