module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows44

def input0 : Chunk := ⟨0,
      wordBlock 24 40 0x57281d6a30ee6a3aca6ab0f17a30f17a3aca7ab0f1834b0a8ac3338ccd2a8f4b0aa55173a55d61ad5171ad5d61af515cb15173c8e19dc9e0ead0e15cd0e1aad0e654d0e794d4e19dd4e1aad4e7942556b1255ae125aae126b6b149ed2a4a378a6e01736ec17390ea5c929d54935a5cb5019dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m355108.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 56 0x991ade9ab2329abae1ab4d20ac540bb35159b3515cb830eeb8346eb91ca0b9942eba30f1ba342eba346ec2c670c5a6b5c630eec6b0f2c9e1aac9e1accc819dcd0225cd515ccec173d063a5d0e1aad46225d4678ad4e19dd5e1ac0558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a11d20a34448c0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m237010.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 55 0x9abacaaa30f1ad5d61b15d61b8842eb9040db9144cb9942eba040dba30eeba30f1ba346ec430dac450e9c5a6b1c6268dc636b1c8e794cc5333ccc173ccc322cd515cce0233cec233cec303d0678dd0e1aad4668dd4678dd4e1aad5e38506356908e8da1153b429eae229eb222ec4032ec54335e4054f580353564c5998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40dac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m237010.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 39 0x74e81d74e89d845ca185aae185aca195aca1990233991a5ca1aca1a8e19da8ed2aa9ed2aaa30f1b990eeb9946eba30eec29654c55173c636b1cd5233ce0173ce0233ce0333cec173cec233cec33328e79434842e34e7944d081d4d5d61515d6171e1aa863aca9602339a02339a3acaaab0f1c7515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m118912.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 60 0x9b5ad9ab4d2bb35159b8346eb83ca1b8540bb91d20bb2448bb540bc190eec1a6b5c5a3a5c5a688c5a690c5a6b1c5e16cc8e0eac9e1acc9e3a5cc515ccc5173cc5221cc819dccc650cce15cd05654d1e1aad1e1acd46225d4e794d5a225d5e1aa0558990558d90a333210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b910dec0c650c0c690c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m197644.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 59 0xa9119cab4d13b830f1b83ca1b83d22b9040db9042eb9144cbb40dac0c693c19326c19654c1a68dc1e302c4515cc4e0eac5a68dc8e794c9e384c9e385cc5169cc5174cc5233ccc302ccc333cd9226d0e1aad4668dd4e794d5e3a206256908c8da1113b41153b429eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m197644.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 55 0xa900deaa3d2ab91d20ba30f2ba342eba346ebb2448bb540bc1916cc5a3a5c5a688c5e16cc626b1c6b0f2c6b6b1cc516ccc5221cc5654cc6225cc819dccc333cce15ccd515ccd5333cd9320cda225cde16ccec3330558990a33320a33b210e46c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b910dec0c650c0c690cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m79546.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 56 0xaa30f1ab4d13b83ca1b8842eb8846eb9144cba040dba30f1ba342eba346ebb40dac19654c226b1c2c333c4c0eac5a385c5a68dc5e0eac630f1c636b1cc5169cc5174cc5333cc8173cc8226cc8303cd0173cd5233cda169cde20506256908c8da08e8da1153b429eae229eb222ec4032ec54335a40535e4054f580353564c53578c5998c6706a4c7291747291b486bd519722059723859a92069ab206a83d22ab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m79546.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 56 0xb15173b8346eb83ca1b900f5b91ca0bb1448bb30dec1a648c5d16bc8e19dc9e1aacc5233cc5333cc819dccc650cd816bcdc16bcdd16cd0e654d191acd46225d4678ad46794d5a225d5e1aad5e1acd5e3a50558990558d90a33320a33b210e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907601b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900dec0c650c0c690c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m184522.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 53 0xa55d61b8342eb9115cb91446bb144cbb30dac1a691c4515cc4b0eec86794cc5221cc5233cc5691ccc322ccd15cccd169cd8303d0e15cd0e1aad4668dd46794d4819dd4e19dd4e1aad4e794d5e38506256906356908c8da08e8da1153b429eae229eb222ec54335e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519723859a9206a83d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m184522.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 55 0xab4d10b81448b830eab830f2b8340ab90ca5ba342eba346ebb040bbb10debb30dec29656c4a690c5a6b5c62688cc4320cc515ccc5221cc5321cd515ccd5333cd8225cdc16bce0173cec173cec3320558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900dec0c650c0c690c1a320cc816b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m66424.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 54 0xba040dba30f1bb0406bb144cbb30dac2268dc226b1c4b0eec5a68dc626b1c630eec630f1cc5169cc5233cc5794cc816ecc8233ccc1aaccd169cd0173cd0226cd515ccd5173cd8206cdc322cdd169cdd303cec17306256908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f480353564c53578c599806706a4c7291747291b486bc9186bd51972205972385a83d22ab40daab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m66424.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 57 0x9ab332ab4d10ab4d20ab4d2baf554bb15173b3554bb8342eb838d6b90235b91448b91670c1a6b5c4378ac450d9c5a0e8c5a688c5a6b1c8e1acc9e1accc515ccc5233cc819dcc881eccc332ccc690cccb18d0e794d46225d4678ad5e1aad5e3a50558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a11d20a34448b910dec0c650ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m180148.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 56 0x9abacaa8640da86d54ad5174ad5d61af554cb15d61b838d1b83ca1b83d61b910eeb9144cb91674c1a0e9c1a691c4378ac43ae6c45174c45694c8e794cc5221cc5333ccc173ccc233ccc302d1e1aad4678dd4e1aad4e794d5e38506356908e8da1153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m180148.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 57 0x98842e999a609a9a609ab2319ab3329abae1a86d54aa30f2ab478aab4d10ab4d2bb83ca1b9146cb990eeb9946cba040bba30f1ba346ec2c6b0c4378ac556b1c5a6b5c630eecc515ccc5321cc819dcc8816ccc1aaccc332cd0225cec173cec3320558990558d90a333210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a11d20a34448b910dec0c650c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m62050.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 59 0xab4d13b838d1b83ca1b83d51b880eeb9040db9081db9144cba040dba30eec1a321c1a385c29674c45694c45ae1c5a68dc6268dc630f1c6b171c6b691cc5173cc554ccc578ccc5813cc8226cc842eccc233ccc322cccb1acd515cce0173ce0333cec30206356908e8da1153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m62050.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 57 0xab4d2bb90ca5b91448bb2448bb440bbb50d9bb540bc1a325c4378ac438d6c45794c5a0e8c5a3a5c5a690c5a6b5cc5221cc5333cc554bcc5654cc842ecc8816ccc158ccc333cccb18cce15ccd916ccd9320cda320cde2250558990a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d6b519d6c51ed6c622a48622b0862989062c8907601b5872ad9875ad9988a5e988adea11ca0a11d20a32448b910dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m22684.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 52 0xa32ca1a3444aa83d51a9119cab4d13b838d1b900eeb90446b9146ebb40dabb5403c19654c1a0e9c1e322c4568cc45ae1c5a385cc5169cc5173cc5333cc5654cc8226cc8333cde205cde30206256908c8da1113b429eae229eb222ec4032ec54335a40535e4054f480353564c53578c5998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m22684.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 54 0x96e3b59ab232a32ca5a960f2ab4d2bb8346eb83ca1b90235b91ca0bb040bbb30dec19656c4b159c5a168c5a6b5cc4320cc5171cc5221cc540bcc8656cc8816ccc158ccc233ccc320ccc650cdc16b0558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a34448b910dec0c650c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m9562.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 57 0xa34d22a960daa9619db900ddb91226b91446b930dabb144cbb30dabb3406c1a68dc1a691c1a6b1c1c322c4b0eec5a385cc5173cc5321cc5654cc5794cc881dccc173ccc322ccc333ccc813ccd15ccd8205cd820606256908c8da1153b429eae229eb222ec54335e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m9562.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 34 0x552330a342e10e81d2d56b135aae14f478a5a3d2a62c173706aca746aca94ea5c9a9d54a3219da83d61b83d61c0c1aac190eec45794cc579406346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173875a5c94ed54a83ca1b9119ccc80eeccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m60592.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 42 0x783aca7a30ea7ab0f180cd2a8ac3338b4aca8f4b0aa55ca1a55d61a7515cac5d54ad5d61af515cb05d61b15173b1519cb15d61c86794c8e0eac8e19cd06654d0678ad06794d0e15cd0e19dd0e794d46794d4e19cd4e7942556b1255ae125aae126b6b14a378a4a3d2a4b478a6e01736ec17390ea5c90ed54b7219dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m354622.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 54 0x988c6e9a9a609ab2319ab2329ab2f29abcd6ac540baf554bb3519cb83c16b83c56b8846eb900f5b9105eb9946cba30f1ba346ec6b6b1c9e1aacc515ccc5361cc570bcd5159d0e15cd0e19cd1e3a5d46225d463a5d46794d5e1aad5e3a50558990a333210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a34448c0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m236524.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 58 0x9a92349ab2f19abacaad5d61b151b4b35544b8846eb91444b9144cb91c26b91ce6b990eeba30eeba30f1c19654c45361c45694c45754c636b1cc5321ccc16accc173cd0226cd5333ce0173ce0233ce0333cec302d0e1aad4678dd4e1aad4e79406356908e8da1153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd51972205972385a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m236524.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 56 0xab4d2bb3519cb3554bb8346eb83cd6b9105eb950f1bb440bbb540bc1a325c1a6b5c436b1c5a690c5a6b1c5e0eac5e16cc9e0eac9e1aacc515ccc560bcc570bcc6225cce15ccd9320d0e15cd191acd46225d5a3a5d5e1aad5e2250558990a33320a33b210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862c8907621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b910dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m197158.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 58 0xa8658db8342eb8346eb83ce6b9142eb9146ec0c333c1a68dc1e322c452e1c45754c4c0eac8e794c9e302cc5333cc816ecc8233cc8753ccc16accc233ccc302ccc333cda169cde302d06794d0e1aad1e385d4668dd4678dd4e794d5a20506256908c8da08e8da1153b429eae22ec54335e4054f580353564c53578c5998c6705a4c706a4c7291747291b486bc9186bd519723859a92069ab206a83d22a86d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m197158.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 53 0xab50d9b910f0ba040bba30f1ba30f2ba346ebb2448bb540bc5a6b5c5e16cc626b5c630eec6b0f1c6b0f2cc5173cc5361cc570bcc6225cc812bcd5173cd5333cd916ccec233cec3330558990558d90a333210e46c10e56c2ac7b23506b54e0d2b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900deb910dec0c650c0c690c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m79060.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 55 0xb8846eb90c26b90ce6b9144cb91c26ba30eeba30f1ba346ebb5444c19654c452e1c6268dc636b1cc5321cc5613cc5754cc8173cc8613cc8713ccc233ccc322cd0226cd515ccde302ce0333cec23306256908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m79060.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0xb0554bb15173b3554bb81448b8346eb83c16b83c56b83cd6b91070b91448bb00debb040bbb30dec1a688c4b0dec863a5c9e3a5cc4320cc560bcc570bccc12bccd15ccd816bcdc16bcdd16cd05654d0e19dd0e794d191acd46225d463a5d4678ad46794d4819dd4e19dd4e1aad4e794d5a225d5a3a50558d90a333210e56c2ac7b23506b54e0d2b4e0d6b51ed6c622a48622b0862c890872ad9875ad9988a5e988adea11ca0a11d20a32448a34448c0c650c19320⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m184036.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m355108,[input0]⟩,⟨cubeModes.m237010,[input1]⟩,⟨cubeModes.m237010,[input2]⟩,⟨cubeModes.m118912,[input3]⟩,⟨cubeModes.m197644,[input4]⟩,⟨cubeModes.m197644,[input5]⟩,⟨cubeModes.m79546,[input6]⟩,⟨cubeModes.m79546,[input7]⟩,⟨cubeModes.m184522,[input8]⟩,⟨cubeModes.m184522,[input9]⟩,⟨cubeModes.m66424,[input10]⟩,⟨cubeModes.m66424,[input11]⟩,⟨cubeModes.m180148,[input12]⟩,⟨cubeModes.m180148,[input13]⟩,⟨cubeModes.m62050,[input14]⟩,⟨cubeModes.m62050,[input15]⟩,⟨cubeModes.m22684,[input16]⟩,⟨cubeModes.m22684,[input17]⟩,⟨cubeModes.m9562,[input18]⟩,⟨cubeModes.m9562,[input19]⟩,⟨cubeModes.m60592,[input20]⟩,⟨cubeModes.m354622,[input21]⟩,⟨cubeModes.m236524,[input22]⟩,⟨cubeModes.m236524,[input23]⟩,⟨cubeModes.m197158,[input24]⟩,⟨cubeModes.m197158,[input25]⟩,⟨cubeModes.m79060,[input26]⟩,⟨cubeModes.m79060,[input27]⟩,⟨cubeModes.m184036,[input28]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28]

theorem span355108 : cubeModes.m355108.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span237010 : cubeModes.m237010.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span118912 : cubeModes.m118912.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span197644 : cubeModes.m197644.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span79546 : cubeModes.m79546.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span184522 : cubeModes.m184522.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span66424 : cubeModes.m66424.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span180148 : cubeModes.m180148.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span62050 : cubeModes.m62050.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span22684 : cubeModes.m22684.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span9562 : cubeModes.m9562.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span60592 : cubeModes.m60592.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span354622 : cubeModes.m354622.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span236524 : cubeModes.m236524.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span197158 : cubeModes.m197158.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span79060 : cubeModes.m79060.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span184036 : cubeModes.m184036.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

end Seven.GateBits.cubeRows44
