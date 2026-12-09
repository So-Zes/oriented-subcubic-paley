module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix01121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows35

def input0 : Chunk := ⟨0,
      wordBlock 24 42 0x4e89d05089d0953330a033312046e12346e295ae12a97942d942e35942e3697944dad614ded2a4f281d51ad6152378a5b281d606b0a623b0a7201737221717231aa7631aa84ed54874aca96c2339ac2339b5a5ca03ca1a15ca1a9019da9119cb950f1c05654c0e654c480eec4c0eacce15c29aae13556b153478a869d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m40204.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 60 0xb8346eb83d61b9145eb91ca0bb00debb10debb1448c1a328c4a690c4d16cc5a688c5d16cc8378ac9e1accc4320cc5161cc5333cc5794ccc318ccc690cd8225cdc16bcdc320d05654d0e15cd0e1acd0e794d191acd1e3a5d46225d4678ad4819dd4e1acd5a3a5d5e1ac0558d90a33320a33b210e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c890872ad9875ad9988a5e988adea11ca0a11d20a32448a34448c0c650c19320ccc16b ++
      wordBlock 24 4 0xb15173b81448b830f2b8342e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m184546.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 60 0xb8346eb90426b910e6b9142eb9144cbb0446bb144cbb30dabb3406c1c322c45794c4a691c5d169c8e1aac9e1aac9e3a2cc4322cc578ccc8153cc8173cc8313ccc153ccc173ccc322cd8206cd8226cd8303cdd169d063a2d4668dd4819dd4e1aad5e385d5e3a206256908c8da08e8da1113b429eb222ec4032ec54335e4054f580353564c5998c6705a4c706a4c7291747291b486bc919722059723859a92069ab206a86d22ab40daab419ac45691c5a0e9c5a169 ++
      wordBlock 24 3 0xb0654cb1519cb3554c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m184546.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 53 0xab4d20bb2448bb540bc1a668c436a1c4378ac456a1c480dec4816bc4b0dec4d0d9c4e0eac5a3a5c5a6a5cc514bcc515ccc516ccc5794cc8656ccc310ccc650ccd15ccce15ccd9320cda225cde16ccde2250558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a4862989062c8907601b5872ad9988a5e988adea11d20a32448a34448b900deb910dec0c690c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m27082.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 53 0xab4d22bb040dbb4403c0c322c0e654c19654c1966ec1a0e9c1e322c45174c45794c4a169c4d0e9c4e0eacc514ccc5169cc5333cc578ccc8333ccc213ccc31accc322ccd15ccce15ccd9226cda20506256906356908c8da08e8da1113b41153b429eb222ec54335e4054f580353564c5998065998c6705a4c706a4c7291747291b486bc919722059723859a92069ab206a83d22a86d22ab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m27082.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 60 0xab4d18ab519cb8346eb838d6b83d61b8540bb90ca5b91460bb2448bb540bc0c333c4378ac438d6c43ae1c4816bc5a225c5a688c5a6a5cc540bcc5654cc5794cc5b0bcc819dcc8225cc8656ccc233ccc310ccc333ccc690cce15ccd916ccd9320cde16ccde2250558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b519d6c622a4862989062c8907601b57621b5872ad9988a5ea11ca0a11d20a32448a34448b900dec0c690c19320c1a320cc816bccc16b ++
      wordBlock 24 1 0xab4d0b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m22708.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 60 0xa32ca1a3419aa3544ca8640da8644ca9119cb900e6b90466b9081db91426b9142ebb4403bb5403c0c32ac19646c19654c1966ec19a66c1a0e9c1e322c43226c5a6b1cc5161cc5174cc5233cc578ccc8173cc8313cc8333ccc1aacccb1acde205cde32206256906356908c8da1113b41153b429eae229eb222ec54335a40535e4054f480353564c53578c5998c6706a4c72917486bc9186bd519722059723859a92069ab206a83d22ab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m22708.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 38 0x74615cb831aacc50f105523310e81d2d56b14f478a5a36b15a3d2a62c173746aca746b0a94ea5c94ed2aa1115ca3219db83ca1b83d61b90173c0c1aac4378acc5654cc579406346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a762171875a5c94ed54a83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m178714.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 35 0xc2c2332d56b14f478a5a3d2a62217162c173705ae1746aca7600ee7620f194ea5c9a9d54a1115ca3219da86d54b83d61b90173c190eec4378acc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a875a5c94ed54a83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m60616.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 36 0x35a5614f48ca76c1739a9394bb519ccde0ea2d56b15a3d2a6220f162c173746b0a7600ee94ea5c94ed2aa1115ca3219db83ca1b9115cc0c1aac190eecc5654cc819dccc1aa06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173875a5c94ed54a83ca1c45654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m21250.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 35 0x8e81d10e89d1152332d56b15a3d2a6220f162c173706aca746aca7600ee94ea5ca1115ca3219da83d61b83d61b90173c0c1aac190eecc5794cc819d06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173875a5c94ed54a83ca1b9019dc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m8128.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 60 0xb83c56b8540bb9146eb91c60b950f1bb20d9bb2448bb440bc5a0a8c5a171c5a6a5c5e0eac5e16cc9e0eacc515ccc5333cc560bcc570bcc5754cc8616ccc310ccc318cce15ccd9320cda225d05654d0678ad0e19dd1e3a5d46225d4678ad4819dd5e1acd5e3a50558990a33320a33b210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907621b5875ad9988a5e988adea11ca0a11d20a32448a34448c0c650c19320c1a320ccc16b ++
      wordBlock 24 5 0xb06d54b3519cb830eeb8346eb83c16⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m197182.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 60 0xb910eeb9144cbb240dbb5403c1e322c4e0eac5a2e1c5a361c8678dc9e322c9e3a2cc5333cc8153cc8173cc821dccc173ccc31accc333ccc713cda169d06794d0e19dd1e1aad463a2d4668dd4819dd4e1aad4e79406256906356908c8da08e8da1113b41153b429eae22ec54335e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac43691c45691c5a0e9c5a169 ++
      wordBlock 24 7 0xb1519cb3554cb830eeb8346eb83cd1b83ce6b900e6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m197182.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 44 0x5089d0953330a033310846e12046e12346e295ae12d942e35942e36979436b6b14dad614ded2a4f281d51ad6152378a5b281d606b0a623b0a7201737231aa7631aa84ed54874aca96c2339ac2339b4aca9b5a5ca03ca1a05ca1a9019da950f1b950f1c05654c06654c480eec4e15ccce15c3556b14e3d2a72c17398ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m39718.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 57 0xbb4448bb540bc432a1c4378ac480dec4816bc4e15cc5a0a8c5a171c5a225c5a2e1c5a688c5a6a5c5e0eacc5173cc5333cc5654cc570bcc6225cc8616cc8656ccc310ccc320ccc710cce15ccd9320cde2250558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b519d6c51ed6c622a48622b0862c8907601b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m20764.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 56 0xb91474bb544cc0c32ac19654c19674c1a6a9c452e1c45794c4668dc4c0eac5a2a1c5a2c1c5a2e1c5a6a9c5a6b1cc5233cc5361cc5691cc5794cc6322cc8153cc8173cc8713ccc173ccc1aaccc31accc613cd9226cda16906356908c8da1113b429eae229eb222ec54335a4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519723859ab206a83d22a86d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m20764.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 17 0x558e10a338a10e55429aae13556b14e3d2a53478a86bd7198ea5c35579c4e3d71620a6e7458a1a10d33b86454c0869dcc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m216568.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 23 0x558e10a338a10e55429aae129eb2a3556b14e0d734e3d2a53579c72c173869d5486bd7198ea5cab219dc590ee35579c4e3d71620a6e7458a198eaeab86454c0869dcc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m41608.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 38 0x70618a74618a94e39494e3aa97221d98821da1145ca32c9da34d0aa830e1a86194ab418aab4d0ab830e1b9041db90433b9145cc0c32ac1966ec1a6a1c430cac45154c5a0e1c5a6a1cc5154ccc32a0558e10a338a10e45410e55429eaea29eb2a35069d4e0d334e0d7353579c86bcb1988a6e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m197614.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 39 0x729a5474619494e21d94e39494e3aa97239d972c9d9abaf1a32c9da830e1ab418aab4d0ab830e1b90433b9145cc0c32ac1966ec43161c45154c5a0e1c5a6a1cc5154cc821dcc822e0558a10558e10a330a0a338a10e45410e55429eaea35069d35079d4e0d7353565c53579c86bd71988a6e988aee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m79516.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 20 0xa330a10e45429aae13556b14e0d334e3d2a53579c72c17386bcb1988a6e98ea5cc590ee35579c4e3d71620a6e7458a1a10d33b86454c0869dcc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m40150.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 39 0x97239d972c9da1145ca32c9da34d0aa830e1a86194a86d0ab830e1b90433b9145cc0c32ac1966ec1a6a1c430cac450e1c45154c456a1cc5154cc821dcc822eccc32a0558e10a330a0a338a10e45410e55429eaea29eb2a35069d35079d4e0d334e0d7353565c53579c86bcb186bd71988a6e988aee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m184492.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 40 0x5a38f1875d5c94e39d94ec9d97239d972c9d9abaf1a1145ca34d0aa86d0aab418aab4d0ab830e1b9041db90433b9145cc0c32ac1a6a1c430cac436a1c5a161c5a6a1cc5154cc821dcc822eccc32a0558a10558e10a330a0a338a10e45410e55429eaea35069d35079d4e0d334e0d7353579c86bd71988aee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m27028.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 24 0xc1922ec4330a06346e08e89d0a338a29eb2a2d5ae135079d4e0d3351ed2a53565c5a378a706b0a76017376217186bd71875a5c94ed54988a6e988aeea83ca1b9119cc45654ccc0ea⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m8074.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 19 0x29eaea4e3d2a53478a53565c53579c72c173869d5486bcb1988a6e988aee98ea5cab219dc590ee620a6e7458a1a10d33b86454c0869dcc330a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m39664.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 60 0x7ab8d696c3b296cc909902339a92339a92359ab2359b5ad9a8ed2aa9ed2aaa3d2aab519cad5d61af5159af554bb05d54b83656b90233ba046eba346ec05654c438d6c5a16bc636b1c6b171c8678ac9e3a5cc554bcc881ecd5333cde225cec332d1e3a5d4678ad5a3a5d5e3a50558d90a33b210e56c2ab7b22ac7b23507b54e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988adea11d20a32448b900deb910dec0c690c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m258076.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 60 0xa8cd13a911b4aa30f1ad0173ad5174af5543b15d61b35543b838d1b880eeb900dab90233b91226b91674ba30eebb240dbb4403c2268dc29674c2c333c4e15cc55174cc554cccc813cce15ccd0173cd5333cec302d0e1aad1e385d4678dd4819dd4e19dd5a385d5e1aad5e38506256906356908c8da08e8da1153b429eb222ec54335a40535e4054f48034f580353578c5998c6706a4c7291b486bd519723859a92069ab206a83d22a86d22ab419ac45691c5a169 ++
      wordBlock 24 7 0x77289d972203974203974382990233990ae69b4ada⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m258076.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 18 0x62965470579470678a72979474678a7626b187289d94889d94e89d97289da86b0ab83acac1aca1c43d61c45d54c5ad61cc5d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m24067.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01121.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 29 0x11517311519c2ac3332d03332d53332ec3333502334e042e51946e59946e5a046e5a346e6226b162965470678a72979474678a87289d94889d94e89d97289d98881da11a5ca34b0aa86b0ab83acac1aca1c43d61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m201214.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 30 0x10e1aa11519c2ac3332d03332d53332ec3333502334e042e51946e59946e5a046e6226b162965470579470679472979474678a87289d94889d94e89d97289da11a5ca83ae1a83b0aa86b0aab4b0ac0cd2ac43d61c45d61c5ad61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m83116.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m40204,[input0]⟩,⟨cubeModes.m184546,[input1]⟩,⟨cubeModes.m184546,[input2]⟩,⟨cubeModes.m27082,[input3]⟩,⟨cubeModes.m27082,[input4]⟩,⟨cubeModes.m22708,[input5]⟩,⟨cubeModes.m22708,[input6]⟩,⟨cubeModes.m178714,[input7]⟩,⟨cubeModes.m60616,[input8]⟩,⟨cubeModes.m21250,[input9]⟩,⟨cubeModes.m8128,[input10]⟩,⟨cubeModes.m197182,[input11]⟩,⟨cubeModes.m197182,[input12]⟩,⟨cubeModes.m39718,[input13]⟩,⟨cubeModes.m20764,[input14]⟩,⟨cubeModes.m20764,[input15]⟩,⟨cubeModes.m216568,[input16]⟩,⟨cubeModes.m41608,[input17]⟩,⟨cubeModes.m197614,[input18]⟩,⟨cubeModes.m79516,[input19]⟩,⟨cubeModes.m40150,[input20]⟩,⟨cubeModes.m184492,[input21]⟩,⟨cubeModes.m27028,[input22]⟩,⟨cubeModes.m8074,[input23]⟩,⟨cubeModes.m39664,[input24]⟩,⟨cubeModes.m258076,[input25]⟩,⟨cubeModes.m258076,[input26]⟩,⟨cubeModes.m24067,[input27]⟩,⟨cubeModes.m201214,[input28]⟩,⟨cubeModes.m83116,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span40204 : cubeModes.m40204.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span184546 : cubeModes.m184546.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span27082 : cubeModes.m27082.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span22708 : cubeModes.m22708.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span178714 : cubeModes.m178714.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span60616 : cubeModes.m60616.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span21250 : cubeModes.m21250.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span8128 : cubeModes.m8128.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span197182 : cubeModes.m197182.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span39718 : cubeModes.m39718.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span20764 : cubeModes.m20764.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span216568 : cubeModes.m216568.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span41608 : cubeModes.m41608.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span197614 : cubeModes.m197614.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span79516 : cubeModes.m79516.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span40150 : cubeModes.m40150.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span184492 : cubeModes.m184492.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span27028 : cubeModes.m27028.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span8074 : cubeModes.m8074.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span39664 : cubeModes.m39664.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span258076 : cubeModes.m258076.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span24067 : cubeModes.m24067.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span201214 : cubeModes.m201214.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span83116 : cubeModes.m83116.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows35
