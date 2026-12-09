module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix01112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows38

def input0 : Chunk := ⟨0,
      wordBlock 24 60 0x9ab656a45d54ab4d2baf5159af554bb3515cb3519cb3554bb8346eb83ca1b90233b9146eb91ca0c0c333c1a6b5c438d6c5a0eec5a688c5a6b5c9e1aac9e3a5cc5333cc8816ccc690cccb18d0678ad0e794d46225d4678ad4e19dd5e3a50558990a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b51ed6c622b0862989062c8907621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c0c690c19320ccc16b ++
      wordBlock 24 2 0x9a9d549ab0f2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m180154.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 57 0x972ca1988d539a9a4c9abaca9abae6a34d22a86d54ad5174ad5d61af5543b35543b830eeb900f1b9081db910eeb91444c19a66c45794c45ae1c8e794c9e384cc5333cc8169cc8173ccc302d1e385d4678dd4e1aad4e794d5e20506256906356908c8da08e8da1113b429eae229eb222ec54335a40535e4054f48034f580353578c599806705a4c706a4c7291b486bc919723859a92069ab206a83d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m180154.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 60 0x972ca59abae1ab419dab454bab4d10b838d6b83d61b9040bb9946eba040bba30f2ba342eba346ec29654c438d6c4554bc5515cc55173c5a688c5a6b5c630eec636b1c6b171c6b6b1cc540bcc8816cc881dccc333cccb18cd0225cec3320558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a11d20a34448b900dec0c690c1a320cc816bccc16b ++
      wordBlock 24 1 0x95e3a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m62056.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 60 0x9abae6a34d13a86d54a8ed2ab830eeb880eeb9081db91226b9144cba040dba30eec19a66c1a68dc4378ac45794c45ae1c5a8c1c6268dc630eac63171cc5173cc5654cc5794cc815ccc8226cc842eccc169ccc233ccc303ccc813cd515ccd5333ce017306256906356908c8da1113b429eae229eb222ec4032ec54335e4054f48034f580353578c5998c6705a4c706a4c7291747291b486bc9186bd519723859a92069ab206a83d22ab419ac43691c45691c5a169 ++
      wordBlock 24 3 0x991a5c9992069abaca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m62056.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 60 0xab519cb838d6b90235b9040bb9081ebb2448bb50d9bb540bc03656c0c333c19688c1a6b5c436b1c4378ac43ae1c45794c4816bc4c0eac4e0eac5a16cc5a171c5a690c5a6b5cc515ccc5320cc5333cc5654cc815ccc8333cc8816ccc233ccc650ccc690cda225cde2250558990a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a4862c8907601b57621b5872ad9875ad9988a5ea11d20b910dec0c650c19320cc816bccc16b ++
      wordBlock 24 4 0xa32ca5a34d2ba863a5ab4d2b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m22690.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 60 0xa1146ea32c91a32ca1a32ca9a3419aa35444a83d51a911b4b838d1b83d22b9046eb9081db9144cbb5403c0c333c0c691c19302c19654c1a0e9c1a68dc4378ac45174c45ae1c4c0eac4e15cc5a8c1cc5169cc5173cc5333cc8173cc8303ccc1aacda205cde2050625690635691113b41153b429eae229eb222ec54335a40535e4054f48034f580353578c5998c6706a4c7291747291b486bc919723859a92069ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m22690.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 56 0x74689d96e3b59ab235a32ca5a863a5ab454bab4d2bb838d6b90235b9040bb9142ebb30dec1a3a5c45794c4a690c5a0eec5a3a5c5a6b5cc5333cc554bcc5654cc8816ccc332ccc650cd816bcd8225cdd16c0558d90a333210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988adea11d20a32448a34448b900dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m9568.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 58 0xa04d22a32ca1a86d54a93d22a94d22b8342eb90446b9081db91174b91226b9144cb930dabb0406bb3446c04322c19654c1a68dc1a6b1c4a691c5d169cc5173cc5322cc5333cc8173cc842eccc169ccc1aaccc302cd8205cdd20306256908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c7291747291b486bc9186bd519723859a92069ab206a83d22ab40dac5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m9568.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 34 0x2d0ae15a078a872a5c948d54a1942e0552330a342e10e81d4f478a62c173746aca9a9d54a1115ca3219dc0c1aac190eec4378a06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173762171875a5c94ed54a83ca1b9019dc45654cc80eeccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m60598.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 40 0x783aca7a30ee7ab0f180cd2a834b0a8ac3338ec3338f4b0aa43d61ac5d61af515cb05d54b15173b15d61c86794c8c0eac8e19dd05654d06654d0678ad0e794d46794d4e7942556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m354628.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0x9ab2359ab2f29abcd6ac540bac5d61af515cb83c56b83ce1b8846eb9005eb900f2b9946cba040bba30eeba30f1c5a0eec6b6b1c8e19dc9e1aacc515ccc5361ccc710cd5159cd5173cec333d063a5d0e19cd46225d46794d4e1aad5e1aad5e2250558990558d90a333210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11d20a34448b910dec0c650c19320c1a320ccc16b ++
      wordBlock 24 2 0x9a92339a9a60⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m236530.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 60 0x9ab2f19abacaaa30f1ac5d13ad5d61af5543b8346eb8846eb900f1b90c26b90ce6b910dab9144cb91c26ba040dba346ec0c691c430eec636b1c9e384cc8753ccc169ccc322ccc713cd5333cec233cec302d06654d1e385d4668dd4678dd4e19dd4e1aad4e794d5e20506256906356908c8da08e8da1153b429eae22ec54335e4054f580353578c5998065998c6706a4c7291747291b486bc9186bd519723859ab206a83d22ab40daab419ac43691c5a0e9c5a169 ++
      wordBlock 24 1 0x999226⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m236530.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 58 0xab4d2baf540bb3519cb3554bb8346eb83c56b83cd6b90c25b91070b9146ebb20d9c4574bc5a0eec5a688c5a690c5a6b1c5e0eac8e0eac9e0eacc515ccc570bcc815ccce15ccd916ccd9320cda225d0e19dd46225d4678ad5a225d5e3a50a33320a33b210e46c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a4862989062c8907621b5872ad9875ad9988a5e988adea11d20a32448a34448b900deb910dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m197164.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 58 0xb8346eb83c26b83ce6b9040db90ce6b910dab9144cbb5444c1e322c452e1c4668dc480eec4c0eac5a691c8e794c9e385cc5333cc5713cc5754cc8226ccc169cd9226cda205cde302d0e15cd4678dd4819dd5e1aa06256906356908c8da08e8da1113b41153b42ec54335a40535e4054f48034f580353564c5998065998c6705a4c706a4c7291747291b486bc919722059723859a92069ab206a83d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m197164.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 56 0xaa30f1ab50d9ab519cb9005eba040bba042eba046eba30eeba346ebb20d9bb50d9c1906ec432e1c45361c480dec4e0eac5a361c5a6b5c5e0eac6b6b1cc515ccc5171cc560bcc570bcc5754cc6225cc812bcc815ccce15ccd0233cd5333cde16ccec3320558990a33b210e46c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622b086298907601b57621b5872ad9875ad9988a5ea11ca0a34448b910dec0c650c19320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m79066.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 57 0xaa30f1b8346eb8846eb900dab90c66b9144cb91c26ba040dba30f1ba346ebb240dbb4403c0e654c226b1c452e1c45753c480eec63171c636b1cc5333cc8226cc8613cc8753ccc12accc613cd0226cd5174cd9206cda205cec30206256906356908e8da1153b429eb222ec4032ec54335a40535e4054f48034f580353564c5998065998c6705a4c706a4c72917486bd519723859a92069ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m79066.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 60 0xb0554bb15173b81448b8346eb834cab83c56b9105ebb00debb040bbb30dec1a688c4b159c5a0eec863a5c8e19dc9e3a5cc4320cc570bcd8225cdc16bcdd16bd05654d06654d0e19dd46225d4678ad4e794d5a3a5d5e1aad5e2250558990a33320a33b210e46c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c650c0c690c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m184042.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 60 0xb1519cb8344cb8346eb83ce6b910dab9144cbb040dc45174c4b0eec5a691c8e19dc9e384c9e385cc5713cc5753cc5754ccc322ccc613ccc753ccd169cd8226d0678dd0e19dd0e1aad463a2d4678cd4678dd46794d4819dd4e19dd4e794d5e1aa06256906356908c8da08e8da1113b41153b429eae22ec54335a4054f580353564c5998065998c6705a4c706a4c7291747291b486bd519722059723859ab206a83d22a86d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m184042.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 56 0x9a9cd6ab458aab519cb83ce1b90235b90c25b950f1bb20d9bb2448bb440bc432e1c436b1c438d6c5a171c5a2e1c5a690c5a6b1cc515ccc5333cc570bcc5754cc6225cc812bcc815ccc8616cc8816ccc118ccc333ccc56bcce15ccd9320cde2250558d90a33320a33b210e46c2ac7b23506b54e0d2b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5ea11d20a32448b910dec0c650c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m22204.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 59 0xa34446a950f1b8346eb834cab838d1b83c26b83ce6b9081db9142eb9144cbb4403bb5403c19674c19a66c1a68dc1e302c45ae1cc515ccc5173cc5333cc5713cc5753cc8169cc8173cc842ecc8613ccc12accc173ccc303ccc322cccb1acde20506256906356908c8da08e8da1113b41153b429eae229eb2235a40535e4054f48034f580353564c53578c5998c6706a4c7291747291b486bd519723859a92069ab206a83d22a86d22ab40dac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m22204.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 54 0xaa30f1b8846eb90ca5ba040bba30eeba30f1ba30f2ba346ec43361c4574bc45794c5a361c5a6b5c630eac6b171cc5173cc560bcc5654cc570bcc812bcc819dcc8225cc8656cd515ccd5333cec233cec3320558990558d90a33b210e46c2ab7b22ac7b23506b53507b54e0d2b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5ea11ca0a11d20a34448b900deb910dec0c650c0c690cc816b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m60112.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 57 0xa34d22aa30f1b90ce6b910dab9144cb91c26ba040dba30eeba30f1ba342eba346ec1a303c226b1c452e1c45753c636b1cc5322cc8226cc8753ccc169ccc1aaccc322cd0226cd5173cec233cec30306256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc919722059723859a9206a83d22a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m60112.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 47 0x6289d08c33311146e35042e51e794535d615996545a081d62289d62cb0a70619d7061aa706a5c729a5c7461aa74689d76289d86bd61875d61972ca19882339a9a5c9abaca9abae1a1146ea32ca1a830eea830f1a8619ca86d2aab4d2ab830eab830f1b8346eb9142ec19654c430eac430eec43171c4515cc45173c5a171cc515ccc5171cc5333cc8333ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m178048.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 16 0xad5d61b15d61d0e794d4e7942556b125aae126b6b149ed2a4a3d2a6e01736ec17390ea5c929d54935a5cb5019dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m354331.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 36 0x22965443289d57289d663aca80cd2a88cd2a8ac3338b4b0a8ccd2a8f4b0aa43d61a55173ac5d61ad5d61b05d61c86794d05794d0e794d4e7942556b1255ae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m413380.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 36 0x22965432979443289d47289d57289d663aca686b0a6a3b0a6ab0f17a3aca7ab0f1834b0a8ac3338b4b0a8f4b0aa43d61a55173ad5d61b15d61d05794d0e19dd4e7942556b126b6b149ed2a4a378a4a3d2a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m374014.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 58 0x97239d9a9ad69abad69b2a489b4aca9b5ad9aa30eeab519caf454baf5159b1519cb15d61b3519cb3554bb90433ba30f2ba346ebb20d9bb440bc4e0eac5a6a5c5e0eac6b171c9e1aacc5154cc8216cc821dcc822ecd5333d063a5d463a5d4e794d5a3a5d5e1aa0558d90a33b210e56c2ab7b22ac7b23507b54e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988adea11d20b900deb910dec0c690c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m255916.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 60 0x999ae69abaf1a8cd13ad0173ad5173af554cb06d54b15173b830d1b880eeb900dab9041db91466b91474ba040dba346ec2268dc2c302c430e6c5515cc55174c62171c6268dc8678dc8e19dcc822eccc31acda169d0e19dd0e1aad46794d4819dd4e19dd4e1aad5e385d5e3a206256906356908c8da08e8da1113b41153b429eb222ec54335e4054f48034f580353578c5998c6706a4c7291b486bd519723859a92069ab206a83d22ab419ac43691c45691c5a169 ++
      wordBlock 24 3 0x96c233972c9d990233⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m255916.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 38 0x43289d47289d55aca1683b0a686b0a783aca82c333834b0a88cd2a8b4b0a8ccd2aa45d61ac5d61ad0173b1519cc86794c8e19dd05794d0e794d1e1aad46794d4e7942556b1255ae125aae126b6b149ed2a4a3d2a4b478a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m360892.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m180154,[input0]⟩,⟨cubeModes.m180154,[input1]⟩,⟨cubeModes.m62056,[input2]⟩,⟨cubeModes.m62056,[input3]⟩,⟨cubeModes.m22690,[input4]⟩,⟨cubeModes.m22690,[input5]⟩,⟨cubeModes.m9568,[input6]⟩,⟨cubeModes.m9568,[input7]⟩,⟨cubeModes.m60598,[input8]⟩,⟨cubeModes.m354628,[input9]⟩,⟨cubeModes.m236530,[input10]⟩,⟨cubeModes.m236530,[input11]⟩,⟨cubeModes.m197164,[input12]⟩,⟨cubeModes.m197164,[input13]⟩,⟨cubeModes.m79066,[input14]⟩,⟨cubeModes.m79066,[input15]⟩,⟨cubeModes.m184042,[input16]⟩,⟨cubeModes.m184042,[input17]⟩,⟨cubeModes.m22204,[input18]⟩,⟨cubeModes.m22204,[input19]⟩,⟨cubeModes.m60112,[input20]⟩,⟨cubeModes.m60112,[input21]⟩,⟨cubeModes.m178048,[input22]⟩,⟨cubeModes.m354331,[input23]⟩,⟨cubeModes.m413380,[input24]⟩,⟨cubeModes.m374014,[input25]⟩,⟨cubeModes.m255916,[input26]⟩,⟨cubeModes.m255916,[input27]⟩,⟨cubeModes.m360892,[input28]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28]

theorem span180154 : cubeModes.m180154.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span62056 : cubeModes.m62056.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span22690 : cubeModes.m22690.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span9568 : cubeModes.m9568.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span60598 : cubeModes.m60598.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span354628 : cubeModes.m354628.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span236530 : cubeModes.m236530.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span197164 : cubeModes.m197164.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span79066 : cubeModes.m79066.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span184042 : cubeModes.m184042.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span22204 : cubeModes.m22204.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span60112 : cubeModes.m60112.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span178048 : cubeModes.m178048.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span354331 : cubeModes.m354331.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span413380 : cubeModes.m413380.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span374014 : cubeModes.m374014.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span255916 : cubeModes.m255916.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span360892 : cubeModes.m360892.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

end Seven.GateBits.cubeRows38
