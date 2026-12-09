module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows45

def input0 : Chunk := ⟨1,
      wordBlock 24 57 0xb830f1b8346eb9144cb91c26b91c66b91ce6c45174c4b0eec4d691c5a361c5d0e9c8e794cc8226cc8333ccc233ccc322ccc333ccc613cd8206cd8303cdd169d06794d0e19cd4678dd46794d4819d06256906356908c8da08e8da1153b429eae229eb222ec4032ec54335e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m184036.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 59 0xab458ab83c56b83ce1b90c25bb2448bb50d9bb540bc1a325c438d6c4554bc5a0f1c5a2e1c5a688c5a6b5c5e16ccc570bcc574bcc6225cc8235cc856bcc8816cc881dcc881eccc118ccc333cd916ccd9320cda225cde2250558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862989062c8907601b5872ad9875ad9988a5ea11ca0a11d20a32448b900deb910dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m22198.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 53 0xa8650ab838d1b83ce6b9046eb9081db90c26b910eeb9144cb91c26bb240dc0cb1ac45ae1c4c0eacc5169cc5173cc5233cc5321cc5333cc5613cc842ecc8753ccc12accc233ccc613ccc753cde30206256906356908c8da1113b429eae229eb222ec40335a4054f480353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859a9206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m22198.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 53 0xaa30f1ab40d8ab458aab4d10b910dcb91448ba040bba30f1ba346ec1906ec2c333c45361c5a2e1c5a690c5a6b1c630eec63171c6b0f1cc5173cc570bcc5754cc819dcd0225cd5333cec173cec3320558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a11d20a34448b910dec0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m60106.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 51 0xa34d13ab4d13b83ca1b880eeb91074b91174ba040dba30eec226b1c452e1c45694c5a361c6268dc630f1c636b1c6b171cc819dccc322ccc753cd0226cd515ccd5173cd5233ce0173ce023306356908e8da1153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m60106.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 25 0x6ab0ee6ecb0aa75173ad5d54b15d54b4619cb461aab5042ec8e78ac9e19cd1e19dd5e19cd830ead830f12556b1255ae125aae126b6b149ed2a4b478a6e0173929d54935a5cb5019dd880ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m354460.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 46 0x6289d08c33311146e2d042e35e78a4f5d54535d615a081d62289d629a5c62cb0a705173705a5c70619d72919c74619c74681d86baca872d61972ca19882339abaca9abae1a1146ea32ca1a34d2aa830eea83d2aa8619ca861aaa86d2aab4d2ab8342eb9142eb9146ec0c333c19654c430eac43171c436b1c4515cc45171c5a171cc5171cc5233ccc333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m196996.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 49 0x29eb0a35042e5357945a081d62289d62cb0a70619d706a5c72919c729a5c74619c7461aa74689d76219d86baca86bca1875d61948233972ca19882339a9a5c9abaca9abae1a1146ea32ca1a34d2aa830eea8619da861aaa86d2aab40eaab41aaab4d2ab830eab830eeb830f1b8346eb9146ec0c333c19654c430eac450f1c45171c5a0f1c5a171cc515ccc5171cc5233ccc173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m178042.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 59 0x9aba569abad69b2a489b4acaaf515caf554bb3554bb9145eb950f1b9946eba346ebb20d9c4e16cc5e16cc6b6b1c8e1aac9e3a5cd5173cd5333cec333d05654d05794d0e794d46225d4e1acd4e794d5a3a5d5e1aad5e2250558990a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a32448b900deb910dec0c650c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m255910.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 58 0x9abaf19ac233ad5173ad5d61b1119cb15173b830d1b91474ba342ebb240dbb40dabb5444c2c333c4c0eac4e15cc5a161c5e0eac6b171c8e794c9e385cc8153ccc31acda205cec302d1e1aad1e385d4678dd4e19dd5a38506256906356908c8da08e8da1113b41153b429eb222ec4032ec54335a40535e4054f580353578c5998065998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m255910.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 37 0x686b0a783aca834b0a8ac3338ccd2a8ec233a43d61a55173ad5173ad5d61af515cb05d61b1119cb15d61c86794c8e0eac8e794d05794d0e654d1e1aad46794d4e794d5e1aa2556b125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54935a5cb7219dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m360886.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 60 0x9a9ad69ab2329aba56ab519caf454baf515cb15173b15d61b3554bb900f5b90233b90425b9045eb91460b9181ebb20d9bb540bc05654c438d6c5a6a5c5aae1c5e16cc8e794cc5b0bcc8216cc881dccc56bd05654d4678ad4819dd4e794d5a3a5d5e2250558990558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c622a4862989062c8907601b5875ad9988a5e988adea11d20a32448a34448b910dec0c650c0c690c19320c1a320ccc16b ++
      wordBlock 24 1 0x98821e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m199048.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 60 0xa55d61ad5173ad5d61af5543af554cb1119cb15d61b838d1b900e6b90433b9081db91226b9145cb91674bb40dabb5403c1a6a9c8c1aac8e794c9e385cc8153cc822eccc813cccb1acda169d0e19dd1e385d4819dd4e19dd4e794d5a385d5e20506256906356908c8da08e8da1113b41153b429eae229eb222ec54335a40535e4054f480353564c53578c5998c6705a4c706a4c7291747291b486bc919722059723859a9206a83d22ab40daab419ac43691c5a169 ++
      wordBlock 24 5 0x9ab4469abaf19b42039b4ada9b5203⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m199048.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 60 0xb90235b950f1b9946eba00eeba040bba042bba046eba30f2ba342ebb2448bb50d9c2c6b0c438d6c5a6a5c6b0f1c6b171c6b6b1cc540bcc821dcc842ecc881dcc881eccc32acce15ccd0225cd5233cde16cce0173cec233cec3330558990558d90a33320a33b210e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a48622b0862989062c8907601b57621b5875ad9988a5ea11ca0a11d20a32448a34448b910dec0c650c0c690c19320c1a320cc816bccc16b ++
      wordBlock 24 4 0x9abad69b2a48ab4d18b90233⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m80950.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 58 0x990ae69abaf19ac2339b4adaa9ed2aab4d03ab519cb90433b9081db91474b990eeb99444ba30eeba346ebb5403c0c693c0cb1ac1a6a9c2268dc4568cc5a685cc554ccc8153cc881dccc16accc813cd0333cd515cce0233ce033306256906356908e8da1113b41153b429eb222ec4032ec54335a4054f48034f580353564c53578c599806706a4c7291747291b486bd519722059723859a92069ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m80950.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 42 0x53464a745894869c9498e21d98ea54a1089db8644ac0846ecc332104e89d05089d0953330a033312046e12346e2d942e35942e4dad614f281d51ad615b281d606b0a623b0a72017396c2339b4acaa03ca1a15ca1a9119cb950f1c05654c0e654c4c0eacce15c29aae13556b14e3d2a53478a869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m41584.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 58 0x98846e988a56988ad69abad69b1a489b1a5e9b3acaab4d0baf515cb0554bb06d54b8340ab90425b91670b930d9b930f1c01656c438d6c5a0e8c5a6a5c8e19dcc5161cc5221cc5b0bcc8816cc881dccc318d063a5d0e654d4678ad4e1aad5e1aad5e3a50558990a33320a33b210e46c10e56c2ac7b23506b54e0d2b519d6c622a48622b0862989062c8907601b57621b5875ad9988a5ea11ca0a11d20a32448b900deb910dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m185926.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 60 0x9abac29b32069b3adaad0173af5543b15d61b9081db910e6b910f4b91474b91674bb1446bb144cc0cb1ac45154c5a6a9c5d0e9c8e1aac8e794cc5321cc554ccc8153ccc813cd8226cdc322cdd169d06794d0e19dd4678dd4819dd4e794d5e3a206256906356908c8da08e8da1113b41153b429eae229eb222ec54335e4054f580353564c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m185926.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 57 0xab4d0bb838d6b90235b9145eb91460b950f1bb10debb30debb540bc06654c1a325c1aa60c42690c436a1c438d6c5a6a1c5a6a5c5a6a8c5aae1c5e0eacc5221cc5b0bcc8216cc881dccc42bcce15ccd9320cdd16b0558990558d90a33b210e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a4862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m28462.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 57 0xa961b4b83226b8344ab838d1b9145cb91474b930dabb3406c0c693c0e654c1966ec1a6a9c1c322c4568cc4c0eac4e15cc5a8c1c5aae1c5d0e9cc5154cc5321cc821dcc842eccc813cccb1accd169cd8303cdd16906256906356908c8da08e8da1113b41153b429eb222ec40335a40535e4054f48034f580353564c53578c5998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m28462.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 55 0x9902259a9d10ab4d0bab4d18af554bb3554bb90ca5b9946eba042bba30f2ba342eba346ec456a1c5a6a5c6b0f1c6b6b1c8e1aac9e3a5ccc1aacd0225cd5159cd515ccd5233d0e19dd0e654d1e3a5d463a5d4e19d0558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a11d20a34448b910dec0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m236956.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 54 0x9a9a749abd51ab4d03ad5173b15173b35543b83d61b910dcb910e6b9942eba30eec2c302c430e6c636b1c8e794c9e385ccc153ccc31accc32acd515ccd5333ce0233ce0333d1e3a2d4e19dd4e1aad4e794d5e20506356908e8da1153b429eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m236956.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 38 0x77281d77289d991a5ca1aca1a9ed2aaa30eeaa3d2ab880eeb8842eb9942eb9946eba30eec29654c55173c630eec630f1c6b171c6b6b1cd5173cd5233ce0173ce0333cec23328e79434842e34e7944d081d4d5d6159081d71e1aa75e1aa863aca9602339a02339a3acaaab0f1c7515ccf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m118858.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 55 0xaa31b2ab4d0aab50d9ab519cb9141eba30f2ba342eba346ebb540bc2c670c4378ac480eec5a0e8c5a6a5c626b1c63171c6b0f2cc5154cc5794cc821ecc832bccc1aaccc650cd0225cd5171cd5333cec3330558990a33320a33b210e46c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m79492.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 55 0xa3544caa30eeba040dba342eba346ebb240dbb40dac190eec1e322c2c333c45794c5e0eac6268dc63171cc5321cc8153cc819dcc821dccc31accc32acd0226cd0333cd5173cde205ce017306256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m79492.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 54 0xa55ca1ab4d0bb15173b1519cb830e1b8340ab91ca0c1a6a5c456a1c4b159c4d0d9c5a0e8c5a6a1c5a6a5c5a6a8c5d16cc8e19dc9e1accc5154cc821eccc32bd0e19dd1e1acd5a3a5d5e1aad5e1ac0a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862c8907601b57621b5872ad9988a5ea11ca0a11d20a32448a34448b900dec0c650c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m184468.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 55 0xb15174b151b4b3544cb910e6b9145cb91474bb0446c4d15cc5a685c5a6a9c5d0e9c86322c8e794cc564ccc8153cc816eccc153ccc32acd8303cdc322cdd169d0e1aad4668dd4819dd4e794d5e3a206256906356908c8da08e8da1113b41153b429eb222ec54335e4054f48034f580353578c5998065998c6705a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m184468.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 54 0xa8e0eaab4d0bb830e1b83d61b90ca5ba342eba346ebb040bbb1448c4a159c4a690c4b0eec5a168c5a3a5c5a6a5c63171c6b171cc5154cc5221cc5321cc5794cd5233cec173cec3320558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5ea11ca0a11d20a34448b900dec0c650c0c690c19320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m66370.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 54 0xba00eeba040dba046eba30f1bb30dac29674c45794c5a685c6268dc626b1cc5794ccc153ccc1aaccc31accc32acd0226cd0233cd0333cd515ccd5173cd8206cdd203cdd303ce0173ce0233cec233cec33306256906356908c8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc919723859ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m66370.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 53 0xa960f2ab4d0bb9081ebb040bbb30dec0c310c1966ec438d6c456a1c45ae1c5a161c5a225c5a3a5c5a6a1c5a6a8cc5654cc8816ccc22bccc310ccc32accd15ccd8225cdd16bcdd16c0558990558d90a33320a33b210e46c10e56c2ab7b23506b54e0d2b519d6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900deb910dec0c650c0c690c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m9508.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m184036,[input0]⟩,⟨cubeModes.m22198,[input1]⟩,⟨cubeModes.m22198,[input2]⟩,⟨cubeModes.m60106,[input3]⟩,⟨cubeModes.m60106,[input4]⟩,⟨cubeModes.m354460,[input5]⟩,⟨cubeModes.m196996,[input6]⟩,⟨cubeModes.m178042,[input7]⟩,⟨cubeModes.m255910,[input8]⟩,⟨cubeModes.m255910,[input9]⟩,⟨cubeModes.m360886,[input10]⟩,⟨cubeModes.m199048,[input11]⟩,⟨cubeModes.m199048,[input12]⟩,⟨cubeModes.m80950,[input13]⟩,⟨cubeModes.m80950,[input14]⟩,⟨cubeModes.m41584,[input15]⟩,⟨cubeModes.m185926,[input16]⟩,⟨cubeModes.m185926,[input17]⟩,⟨cubeModes.m28462,[input18]⟩,⟨cubeModes.m28462,[input19]⟩,⟨cubeModes.m236956,[input20]⟩,⟨cubeModes.m236956,[input21]⟩,⟨cubeModes.m118858,[input22]⟩,⟨cubeModes.m79492,[input23]⟩,⟨cubeModes.m79492,[input24]⟩,⟨cubeModes.m184468,[input25]⟩,⟨cubeModes.m184468,[input26]⟩,⟨cubeModes.m66370,[input27]⟩,⟨cubeModes.m66370,[input28]⟩,⟨cubeModes.m9508,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span184036 : cubeModes.m184036.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span22198 : cubeModes.m22198.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span60106 : cubeModes.m60106.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span354460 : cubeModes.m354460.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span196996 : cubeModes.m196996.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span178042 : cubeModes.m178042.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span255910 : cubeModes.m255910.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span360886 : cubeModes.m360886.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span199048 : cubeModes.m199048.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span80950 : cubeModes.m80950.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span41584 : cubeModes.m41584.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span185926 : cubeModes.m185926.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span28462 : cubeModes.m28462.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span236956 : cubeModes.m236956.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span118858 : cubeModes.m118858.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span79492 : cubeModes.m79492.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span184468 : cubeModes.m184468.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span66370 : cubeModes.m66370.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span9508 : cubeModes.m9508.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows45
