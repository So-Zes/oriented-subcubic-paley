module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows46

def input0 : Chunk := ⟨1,
      wordBlock 24 58 0xa960daa9619db91226b9145cb91474bb0446bb30dac0c693c1a321c1a685c458d1c4b0eec5a6a9c5a8c1cc5321cc554ccc816ecc842eccc153ccc16accc31accc32acccb1accd15ccd8303cdc32206256908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6705a4c7291747291b486bc9186bd519722059723859a92069ab206a86d22ab40daab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m9508.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 55 0xab40d8ab4d0bab50d9b91c60ba30eaba30f1ba342eba346ebb50d9c1a068c2c670c432e1c480eec4e16cc63171c6b0f1cc560bcc570bcc5754cc821eccc32bcd0225cd5171cd5333cd9320cde16cce0173cec233cec3320558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c622a48622b086298907601b57621b5872ad9988a5e988adea11ca0a11d20a34448b900dec0c650c0c690ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m79006.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 60 0xab4d1ab91474ba30eeba30f1ba346ebb240dc226b1c2c303c2c333c432e6c4e15cc6268dc630f1cc5321cc5753cc5754cc8153cc821dcc8713ccc16accc31accc713ccc753cd0233cd5173cd5233cde205cde322ce0333cec23306256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc919722059723859a92069ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m79006.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 56 0xab4d0bb15173b8340ab83c16b83c56b9145cb91460bb30d9c5a0e8c5a6a5c5d16ccc560bcc812bcc821eccc16acd8225cdd16cd05654d063a5d0e19cd0e794d4678ad4819dd4e1acd5a2250558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900deb910dec0c650c0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m183982.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 55 0xa9619db8344ab90ce6b910dcb910e6b9145cb91474bb040dbb144cc0c653c4b0dac4b0eec5a6a9cc8753ccc153ccc31accc32accc713cd8226cd8303cdc322cdd169d0e15cd4668dd4678dd4819dd5e385d5e3a206256908c8da08e8da1113b41153b429eae229eb222ec54335a40535e4054f580353564c599806705a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m183982.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 42 0x6a3b0a783aca7a30f1834b0a8ac3338b4aca8ec233a550f1a5515ca55173a55ca1a55d61ac5d61ad5d61af515cb05d61b1519cc86794c8e794d0678ad06794d0e19dd0e654d0e794d1e1aad46794d4e7942556b1255ae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54b5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m354406.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 60 0xb830eeb8340ab8346eb8540bb900f5b950f1bb2448bb440bc436a1c5a0e8c5a6a5c5e16cc8e19cc9e1aac9e3a5cc514bcc515ccc5221cc5321cc5333cc815eccc158cd916ccda225d0e794d1e3a5d46794d4e19dd5a3a5d5e1aa0558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907621b5872ad9875ad9988a5ea11ca0a11d20a32448a34448b900deb910dec0c650c19320c1a320ccc16b ++
      wordBlock 24 3 0xb3515cb3554bb830d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m196942.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 59 0xb3554cb830e6b830eeb8342eb900e6b900eeb90466b91474bb4403c0c32ac1a6a9c45694c4e0dac5e0eac8678dc8e794c9e3a2cc5233cc5333cc8153cc8173cc821dccc153ccc16accc233cda169d1e3a2d4678dd4e1aad4e794d5e3a206256906356908c8da1113b41153b429eb222ec54335e4054f580353564c5998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m196942.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 60 0xab4d0bb06d54b3554bb830d6b8340ab8346eb83ca1b900f5b90433b91448b9145ec1a6a5c456a1c5a0e8c5a3a5c5a6a5c5a6a8c5a6b1c9e1aac9e3a5cc514bcc5221cc5654ccc158ccc318ccc32accc650d0678ad06794d0e15cd1e3a5d46225d4e794d5e1aad5e3a50558990558d90a33320a33b210e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a11d20a34448b910dec0c650c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m177988.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 59 0xa83d21b83ca1b9041db90433b910e6b910eeb91426b9145cb91466b9146eb91474c19326c1a68dc1a691c4515cc45694c45794c5a6b1c8e19dc8e794cc5173cc5221cc5233ccc153ccc16accc173ccc313ccc31ad0e1aad4668dd4678dd5e1aad5e3a206356908e8da1153b429eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m177988.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 37 0x5a38ee729194729a5474619494822e94e39494e39d94e3aa97221d9abaf1a1145ca32c9da34d0aa86194ab418ab830cab90433c1966ec5a0e1c5a161c5a6a1cc5161cc821d0558a10558e10a330a0a338a10e45410e55429eaea35069d35079d4e0d7353565c53579c86bd71988aee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m196888.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 36 0x6a30f17a30ee8ac3338ccd2aa55173a55d61a7515cad5173b05d61c86794c8e794d06794d0e19dd0e794d1e1aad46794d4819dd4e19dd4e1aa2556b125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m413356.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 40 0x70ea5c715173715a5c75089d77281d95023395aca1983aca990233991a5ca0cd2aa1aca1a8e19da9ed2aaa30eeb9946eba042ec226b1c29654c2c333c55173c630eac630eec6b6b1cd0233cd5233ce0333cec233cec33328e79434842e34e794515d6159081d71e1aa75e1aa863aca9a0233bab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m295258.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 41 0x47289d57289d683ae1686b0a6a3b0a783ae17a30ee7a3aca80cd2a88cd2a8ac3338b4b0a8ccd2a8ec333a43ca1a45d54ac5d54ad5d61b15173b15d61c8c0eac8e794d05654d0678ad0e19dd0e654d4e19dd4e7942556b125aae149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54b5019db7219dd880ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m356494.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0x7ab8d698846e9a96709ab2329ab235ac5d54ad5d61af554bb90235b910dcb9181eb9946cba042bba30eeba342eba346ec636b1c6b6b1cc881ecd5173cd5333ce0235cec332cec333d063a5d1e3a5d46225d463a5d4678ad4e1aad5e3a50558990a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a32448a34448b900dec0c650c19320cc816b ++
      wordBlock 24 1 0x77289d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m238396.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 60 0x9ab202ad5173af5543b35543b9081db910f4b99444ba040dba30eec45ae1c5a0eec8e19dc9e385c9e3a2cc842ecc881dcd5171ce0173cec302d0e654d1e385d4678dd46794d4819dd4e19dd4e1aad5e205d5e384d5e3a206256906356908c8da08e8da1113b41153b429eae22ec4032ec54335a40535e4054f48034f580353578c5998065998c6705a4c706a4c7291747291b486bc919722059723859a92069ab206a83d22a86d22ab40daab419ac45691c5a0e9 ++
      wordBlock 24 3 0x988ada990233991ae6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m238396.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 42 0x4ccd2a71519c74e81d74e89d75089d77281d77289d845d6185ad61983aca990233991a5ca1aca1a8cd2aaa3d2ab8846eb990eeb9946eba30eeba342ec29654c556b1c62171c626b1c630eec6b0f1c6b6b1cd0173cd5233cd5333ce0233ce0333cec33334842e34e794515d6159081d75e1aa9a02339a3acabab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m120298.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 60 0x9b4acaa7554ba83d16a863a5af554bb05d54b3554bb8344ab900f2b90233c05654c1946ec43690c438d6c4568bc45694c5a16bc5a16cc5e0eac8678acc881dcc881eccc16acd9320cda225cde225d05654d4678ad4e794d5e225d5e3a50558990a33b210e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11d20a32448b900deb910dec0c650c19320c1a320ccc16b ++
      wordBlock 24 3 0x9ab2319ac2339b2a58⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m199030.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 60 0xab4303ab519caf5541af5543b06d54b15d61b35543b8344ab838d1b900dab9081dbb40dabb4403bb5403c0c691c1a885c4c0eacc5321cc5322cc881dcce15ccda205cde205d0e19dd1e384d4819dd4e794d5a385d5e384d5e385d5e3a206256906356908c8da08e8da1153b429eae22ec4032ec54335a40535e4054f48034f580353564c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a9206a83d22ab40daab419ac5a0e9c5a169 ++
      wordBlock 24 6 0x9722019ab2319ab4469b5203a34303a911b4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m199030.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 60 0xa863a5a8cd2ba8ed2aaa30f1aa3d2aab40deb90235ba042eba046eba30f2ba346ebb2448c2c333c43690c438d6c4568bc45694c556b1c5e0eac62171c626b1c626b5c6b171c6b6b1cc5221cc554bcc6225cc842bcc881dcc881ecd0333cd5233cda225cde16cce0233cec233cec3320558990a33320a33b210e46c2ac7b23506b54e0d6b519d6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a32448b900deb910dec19320⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m80932.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 60 0xb99444ba30eeba30f1ba346ebb4403bb5403c0c653c0c691c1946ec2c302c43ae2c43ae6c458d1c4668dc4c0eac4e15cc6268dc630eec636b1cc5321cc5322cc8169cc842ecd5173cd5233cda205cde205ce0173ce0333cec302cec33306256906356908c8da1113b41153b429eae22ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc919723859a92069ab206a83d22ab40daab419ac45691c5a0e9c5a169 ++
      wordBlock 24 9 0x9722019ab2319b5203a950f1ab4303b900dab90233b9081db910f4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m80932.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 55 0x729d549a92339b3adea43ca1a863a5a86d25af454baf515cb05d54b3554bb83656b90233b90235b910dcb910f0c01656c1a321c438d6c4568bc5d16bc8678acc881dccd159d05794d1e3a5d4678ad5a225d5e1aad5e3a50558990558d90a33320a33b210e46c2ab7b22ac7b23506b53507b54e0d6b519d6c622a48622b0862c8907601b57621b5872ad9875ad9988adea11d20a34448b900dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m185908.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 55 0x9ab4469b3adaaf4543b15173b15d61b8340ab838d1b9081db930dabb3406c4b0eec8e794cc5321cc554ccc842ecd8303cdd203d1e385d4678dd4e19cd4e19dd5e205d5e384d5e3a206256906356908c8da1113b41153b429eae22ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291b486bc919723859a92069ab206a83d22a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m185908.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 57 0x9ab6569b1adea8ed2aa9ed2ab838d6b8846eb90235b9946eba042eba342eba346ec1a321c4568bc45694c626b1c626b5c6b171c6b6b1cc5221cc540bcc881dcc881eccc42bccd16ccd0173cd0233ce0233cec233cec3320558990558d90a33320a33b210e56c2ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a4862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a32448a34448b900dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m67810.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 58 0xa8e19da96d22b8846eb9081db930dab99444ba042eba046eba30eeba346ebb1406bb3406c29674c43ae6c4b0eec5a0eec626b1cc5322cc815ccc842ecc881dccc16acccb1accd169cd0173cd5333cdd203ce0333cec233cec302cec33306256906356908c8da08e8da1113b41153b429eae22ec40335a40535e4054f48034f580353564c5998c6706a4c7291747291b486bc9186bd519723859a92069ab206a83d22ab40daab419ac45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m67810.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 29 0xa31aa11519c2ac3332d53332ec2332ec3333502334e042e51946e5a046e5a342e6226b16296547066547467947626b187289d94e81d94e89d98881da11a5ca34b0aa83ae1a86acab83ae1b91a5cc1aca1c45d61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m181534.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 30 0x10e19d10e1aa11119c11517311519c2d53332ec2332ec33335023359942e59946e5a042e5a046e70579470665472979474678a7626b194889d97281d97289da86b0aab4acab83acab83ae1b91a5cc43d61c5ad61cc5d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m63436.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 31 0x2d53332ec2332ec3333502334e042e51946e5a046e5a342e5a346e6226b162965470565470579470678a72965474678a7626b187289d94e89d97281d98881da11a5ca83ae1a86acaa86b0ab83acac0cd2ac43d61c45ca1c45d54cc5d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m24070.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 28 0x10e19d11517311519c2d03332d52332d53332ec2332ec33335023359946e5a046e5a342e70565472965472979474678a74679494889d94e81d97281d98881dab4acaab4b0ab83acab83ae1c43ca1c5ad61cc5d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m10948.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 55 0x9ab332ab454baf515caf540bb83d61b8842eb900f1b90173ba30f1ba30f2ba342ec2c332c45794c630eec6b0f2c8e19dc9e0eaccc16acd5173cd5333cec332d05794d06654d46225d4e1aad5e1aa0558990a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b910dec0c650c0c690c1a320cc816b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m236938.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m9508,[input0]⟩,⟨cubeModes.m79006,[input1]⟩,⟨cubeModes.m79006,[input2]⟩,⟨cubeModes.m183982,[input3]⟩,⟨cubeModes.m183982,[input4]⟩,⟨cubeModes.m354406,[input5]⟩,⟨cubeModes.m196942,[input6]⟩,⟨cubeModes.m196942,[input7]⟩,⟨cubeModes.m177988,[input8]⟩,⟨cubeModes.m177988,[input9]⟩,⟨cubeModes.m196888,[input10]⟩,⟨cubeModes.m413356,[input11]⟩,⟨cubeModes.m295258,[input12]⟩,⟨cubeModes.m356494,[input13]⟩,⟨cubeModes.m238396,[input14]⟩,⟨cubeModes.m238396,[input15]⟩,⟨cubeModes.m120298,[input16]⟩,⟨cubeModes.m199030,[input17]⟩,⟨cubeModes.m199030,[input18]⟩,⟨cubeModes.m80932,[input19]⟩,⟨cubeModes.m80932,[input20]⟩,⟨cubeModes.m185908,[input21]⟩,⟨cubeModes.m185908,[input22]⟩,⟨cubeModes.m67810,[input23]⟩,⟨cubeModes.m67810,[input24]⟩,⟨cubeModes.m181534,[input25]⟩,⟨cubeModes.m63436,[input26]⟩,⟨cubeModes.m24070,[input27]⟩,⟨cubeModes.m10948,[input28]⟩,⟨cubeModes.m236938,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span9508 : cubeModes.m9508.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span79006 : cubeModes.m79006.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span183982 : cubeModes.m183982.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span354406 : cubeModes.m354406.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span196942 : cubeModes.m196942.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span177988 : cubeModes.m177988.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span196888 : cubeModes.m196888.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span413356 : cubeModes.m413356.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span295258 : cubeModes.m295258.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span356494 : cubeModes.m356494.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span238396 : cubeModes.m238396.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span120298 : cubeModes.m120298.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span199030 : cubeModes.m199030.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span80932 : cubeModes.m80932.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span185908 : cubeModes.m185908.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span67810 : cubeModes.m67810.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span181534 : cubeModes.m181534.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span63436 : cubeModes.m63436.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span24070 : cubeModes.m24070.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span10948 : cubeModes.m10948.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span236938 : cubeModes.m236938.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows46
