module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows39

def input0 : Chunk := ⟨0,
      wordBlock 24 37 0x31946e39946e4636b147289d5626b157289d663aca686b0a6a30ee7a3aca80cd2a88cd2a8ac3338ec333a43d61ad5173ad5d61b15173b15d61c8e19dc8e794d05794d4678ad4e7942556b125aae126b6b149ed2a4a3d2a4b478a6e017390ea5c929d54935a5cb5019db7219dd880ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m356518.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 60 0x9902359a92339a96709a9a549ab0f29ab2359abad69abaf2a8ed2aac5d54ad5173af515caf554bb05d54b9045eb9145cba00eeba042bba30f1ba346ec438d6c5a6a5c63171c6b6b1c8678ac9e1accc881eccc32bcd0333cd5333ce0333d05794d0678ad0e19dd1e3a5d463a5d4678ad4e19dd5e3a50558d90a33b210e56c2ab7b23507b54e0d6b519d6c51ed6c622b0862c8907601b57621b5872ad9988adea11d20a32448b900deb910dec0c690c19320ccc16b ++
      wordBlock 24 5 0x77289d7ab0f1972c8898846e990225⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m238420.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 57 0x7601aa762ca977289d7a30ee972c81990ae6991ae6999ae69a92339abac29abaf1ac5d53ad5173af554cb90233b9081db91466b91674b9946eba040dba346ec636b1c86794cc842eccc169ccc813cccb1acd5174d0e19dd1e385d463a2d4678cd4e19dd5e385d5e3a206256906356908c8da08e8da1113b41153b429eb222ec54335a4054f480353578c5998c6705a4c706a4c7291b486bd519723859ab206a83d22ab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m238420.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0x97239d9a92339a9ad69abad69b2a48a863a5ab4d0bab519caf5159af554bb05d54b3554bb830cab838d6b900f2b90233b90425b9045ebb440bc05654c0c32bc0c898c0e654c43688c438d6c5a0eec5a6a5c5a6a8c8e794cc8216cc821ecc881dcd916ccda225d0e19dd4678ad4e794d5e1aad5e3a50558d90a33b210e56c2ac7b23507b54e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988adea11d20a32448b900dec19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m199054.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 60 0xad5173af5543af554cb05d53b1119cb35543b830cab830e6b838d1b900dab9081db91226b91474b91674c19322c1a685c1a6a9c45ae1c4668dc4c0eac4e15cc8c1aac8e794cc5153cc5161cc8169ccc813cccb1acde205d1e385d4e794d5e1aad5e385d5e3a206256908c8da08e8da1113b41153b429eb222ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c7291b486bd519723859a92069ab206a83d22a86d22ab419ac43691c45691c5a169 ++
      wordBlock 24 10 0x972c9d97438298821398846e988ada9ac2339b4ada9b5203a950f1ad0173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m199054.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 60 0x9abad69b2a48a11470a863a5a8cd2bab4d0bab4d18ab519cb838d6b90233b90235b9081db9145eba00eeba042bbb440bc1a6a5c29656c43688c436a1c438d6c5a6a8c5e0eac626b5c6b171c6b6b1cc5154cc856bcc8816cc881dccc32acce15ccd0225cd5333cda225ce0173cec173cec3320558d90a33b210e56c2ab7b22ac7b23507b54e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9988adea11d20a32448b910dec0c690c19320ccc16b ++
      wordBlock 24 2 0x9a9a549a9ad6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m80956.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 60 0x9a9a749b42039b4adaa86194a8cd13a9ed2aaa30f1ab4d03b83226b900dab90433b9081db91466b91474b99444ba040dba30eeba346ebb240dc0c691c0cb1ac19446c1e322c2268dc43ae6c4668dc4c0eacc514ccc5153cc5813cc815ccc842eccc313ccc31accc32ace0173ce033306256906356908e8da1113b41153b429eb222ec54335a40535e4054f48034f580353578c5998c6706a4c7291b486bd519723859a92069ab206a83d22ab419ac45691c5a169 ++
      wordBlock 24 4 0x972c9d974382990233990ae6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m80956.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 37 0x4e89d05089d0953330a033312046e12346e295ae12d942e3697944ded2a52378a5b281d606b0a623b0a7201737221717631aa84ed5496c2339b4aca9b5a5ca03ca1a15ca1a9019da9119cb950f1c05654c0e654c480eec4c0eacce15c29aae13556b14e3d2a53478a869d5498ea5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m41590.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 60 0x9a9ad69ab2359abad69abaf29b1a5c9b3acaa863a5ab4d0bad5d61af515cb05d54b15173b830cab830e1b90233b91670b930d9bb30dec01656c43688c438d6c4554bc5a6a5c5d16cc863a5c8678ac86794cc8159cc881dccc56bcdc320d05794d063a5d0678ad4678ad4e1aad5a3a5d5e3a50558d90a33b210e56c2ac7b23507b54e0d6b519d6c622b0862989062c8907601b57621b5872ad9875ad9988adea11d20a32448a34448b900dec0c690c1a320ccc16b ++
      wordBlock 24 1 0x98846e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m185932.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 60 0x98846e98bada9a82339abaf19b32069b3adaac5d53ad0173ad5173b151b4b15d61b35543b830cab830d1b90433b9081db91226b91474bb040dbb1446bb30dac0cb1ac1c322c4268dc4514cc45ae1c8e1aac8e794cc5153cd8226d05794d063a2d0678dd4678dd4e794d5e3a206256906356908c8da08e8da1113b429eb222ec54335e4054f48034f580353578c5998c6705a4c706a4c7291b486bd519723859a92069ab206a86d22ab419ac43691c45691c5a169 ++
      wordBlock 24 1 0x972c81⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m185932.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0xb930deb950d9b950f1bb040bbb1448bb2448bb30debb440bbb540bc01656c03656c05654c0c32bc1946ec1a6a1c436a1c438d6c4554bc45688c4a690c4b159c4e0eac4e16cc5a161c5a6a1c5a6a5c5e0eacc5154cc5161cc5320cc5b0bcc6225cc815ccc8816cc881dccc310ccc32acccb18ccd15ccd916ccda225cdc320cde16c0a33b210e56c2ab7b23507b54e0d6b519d6c62989062c8907601b57621b5875ad9988adea11d20a32448b900dec19320c1a320 ++
      wordBlock 24 8 0x9b4acaa32c9da961b2ab519cb838d6b90235b9145eb918de⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m28468.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 57 0xa34d0aa34d1aa9619da961b4ab319ab830cab83226b838d1b9081db9145cb91466b91474b930dab950f1bb144cbb4403c06322c0e654c1a685c1a6a9c45154c4668dc4c0eac4e0eac5a8c1cc5161cccb1accd169cce15ccd8226cdc303cdc32206256906356908c8da08e8da1113b41153b429eb222ec54335a40535e4054f48034f5803705a4c706a4c7291b486bd519723859a92069ab206a83d22a86d22ab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m28468.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 31 0xa30f10a31aa10e1aa11119c1151711151732ac3332d03332d533335023351946e59946e5a046e6226b170679474678a7467947626b187289d94889d97289da83ae1a86b0ab83acab83ae1b91a5cc0cd2ac43d61c45d61cc5d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m24094.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 43 0x57281d57289d663aca66b171686aca6a30ee6a3aca6a3b0a6ab0f17a3aca834b0a8ac3338b4aca8ec2338f4b0aa43d61a55173a55d61ad5d61af515cb1119cb15d61c8c1aac8e794c9e0ead05794d0e19dd0e654d1e1aad4e19dd4e7942556b125aae126b6b149ed2a4a378a4a3d2a6e01736ec17390ea5c929d54935a5cd880ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m355060.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 59 0x9aba569abad6ab4d0baf515caf554bb1519cb15d61b3554bb90433b9145eba040bba342eba346ec45794c5a6a5c63171c6b6b1c8e1aac9e1aacc5794cd0225cd5171cd5333d05654d063a5d46225d463a5d4e1aad5e1ac0558990558d90a33320a33b210e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m236962.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 58 0x999ae69a9a74ad5173ad5d61b15173b900f1b910e6b9115cb990eeba046eba30eeba342ec1a6a9c4378ac450e1c62171c636b1c86794c9e385cc815ccc821dccc169ccc1aaccc213cd0333ce0333d0e15cd0e794d463a2d4678dd4e19dd5a38506256906356908c8da08e8da1113b41153b429eb222ec4032ec54335e4054f580353578c599806706a4c7291747291b486bc9186bd519722059723859a9206a83d22ab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m236962.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 40 0x75089d77281d77289d95aca1990233991a5ca1aca1a8cd2aa8e19daa31aaaa3d2ab880eeb8842eb990eeb9942eb9946eba30eeba342ec226b1c29654c2c333c55173c62171c630eec6b171c6b6b1cd0173cd0333ce0173cec17328e7942c842e4d081d4d5d6171e1aa75e1aa9602339a3acaaab0f1c7515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m118864.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 56 0xab4d0bb3519cb3554bb83d61b900f2b9145ebb2448bb440bbb540bc0c32bc190eec1a6a5c4378ac45794c5a3a5c5a6a5c5a6a8c5e0eac8c1aac9e0eac9e3a5cc5794cc8159ccc32bccc650ccc690d4e794d5e2250558d90a333210e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a11d20a32448a34448b900deb910dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m197596.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 56 0xa11474a55173a55d61a950f1b15d61b830d1b900dab910e6bb240dc0c31ac0c691c1966ec1a6a9c1e302c1e322c4668dc480eec5a385c8e19dcc8153cc821dcc8313ccc169ccc1aacda205d0e15cd4668dd4819dd5e205d5e3a206256906356908c8da08e8da1113b41153b429eb222ec54335a40535e4054f580353564c5998065998c6706a4c7291747291b486bc919723859a92069ab206a83d22ab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m197596.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 56 0xaa30f1ab4448ab4d0bab4d18ab519cb83d61ba040bba342eba346ec0c32bc191acc29656c4378ac45794c480eec5515cc5a3a5c5a6a5c63171c6b0f2c6b171cc8159cc8216cc832bccc1aaccc32acd0225cd5171cd5173cd5333cec2330558990558d90a333210e46c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a48622b087601b57621b5872ad9988a5ea11d20a32448b900deb910dec0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m79498.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 59 0x974382a11d22a22ca9b91474b99444ba046eba30eeba30f1bb240dbb5403c19644c1966ec1a0e9c1e322c2268dc2c333c45161c4668dc4c0eac4e0eac6268dc630eec630f1cc5161cc578ccc8153cc821dccc213ccc31acd515ccd5333cd9206cde30206256906356908e8da1113b41153b429eb222ec4032ec54335a40535e4054f48034f580353564c5998065998c6706a4c72917486bc9186bd519722059723859a9206a83d22ab40daab419ac5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m79498.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 58 0xa55173a960f2ab4d0bb15173b1519cb3554bb83ca1b83d61b9145eb91470bb10dec1a3a5c456a1c4b0eec4b159c4d0d9c4d15cc5a6a5c5d16cc8e19dcc5654cc8159ccc32bcdc16bd05654d0e1acd463a5d4819dd4e1aad5e1acd5e2250558d90a33320a33b210e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907601b57621b5872ad9988a5e988adea11ca0a11d20a32448b910dec0c650c19320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m184474.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 58 0xb15174b151b4b830e2b910e6b91474bb040dc1966ec1c303c43226c4578cc5a685c5a6a1c5d169c833a2c8e19dc9e384cc5161cc5313cc8153cc821dccc169cd8226cdc203d0e794d4678dd4819dd4e19dd5e385d5e3a206256906356908c8da08e8da1113b41153b429eae229eb222ec54335a40535e4054f48034f580353564c599806705a4c706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m184474.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 55 0xb900f2b90425ba040bba346ebb040bbb10dec1a3a5c29654c436a1c45794c5a6a5c630f1c630f2c6b171cc514bcc5654ccc1aaccc32acd5173cd5233cd5333cdc16bcec3320558990558d90a333210e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900deb910dec0c650c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m66376.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 52 0xaa30f1b830e6b91474ba040dba046ebb040dbb0446bb144cbb3446c0c31ac6268dc630eecc514ccc8153ccc169ccc32acd0333cd5233cd8226cdd303ce0233ce0333cec233cec33306256906356908c8da08e8da1113b41153b429eb222ec4032ec54335e4054f580353578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m66376.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 58 0x988d2b9ab0f29ab2359aba56a43d61a7554ba863a5ab419dab4d0baf554bb15173b3519cb90425b9145cb918dec1a3a5c1a6a5c438d6c45690c45794c5a3a5c5a6a5c5aae1c9e1acc9e3a5cc815ccc8816cccb18d1e3a5d5a3a5d5e1aad5e2250558990a33320a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c622a4862989062c8907601b5872ad9875ad9988adea11d20a32448a34448b900dec0c650c0c690c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m180100.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 60 0x988ada988d539a96749ab446ad5173ad5d61af5543af554cb35543b3554cb838d1b900f1b90433b9081db910dab91226b91474c1a6a9c43acac4514cc5a685c9e3a2cc5322cc815ccc819dcc842eccc169ccc32accc813cccb1ad0e19dd4668dd4e19dd4e794d5e3a206256908c8da08e8da1113b41153b429eae22ec54335a40535e4054f480353564c5998c6706a4c7291747291b486bc9186bd519723859a92069ab206a83d22ab419ac45691c5a0e9c5a169 ++
      wordBlock 24 1 0x972c81⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m180100.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m356518,[input0]⟩,⟨cubeModes.m238420,[input1]⟩,⟨cubeModes.m238420,[input2]⟩,⟨cubeModes.m199054,[input3]⟩,⟨cubeModes.m199054,[input4]⟩,⟨cubeModes.m80956,[input5]⟩,⟨cubeModes.m80956,[input6]⟩,⟨cubeModes.m41590,[input7]⟩,⟨cubeModes.m185932,[input8]⟩,⟨cubeModes.m185932,[input9]⟩,⟨cubeModes.m28468,[input10]⟩,⟨cubeModes.m28468,[input11]⟩,⟨cubeModes.m24094,[input12]⟩,⟨cubeModes.m355060,[input13]⟩,⟨cubeModes.m236962,[input14]⟩,⟨cubeModes.m236962,[input15]⟩,⟨cubeModes.m118864,[input16]⟩,⟨cubeModes.m197596,[input17]⟩,⟨cubeModes.m197596,[input18]⟩,⟨cubeModes.m79498,[input19]⟩,⟨cubeModes.m79498,[input20]⟩,⟨cubeModes.m184474,[input21]⟩,⟨cubeModes.m184474,[input22]⟩,⟨cubeModes.m66376,[input23]⟩,⟨cubeModes.m66376,[input24]⟩,⟨cubeModes.m180100,[input25]⟩,⟨cubeModes.m180100,[input26]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26]

theorem span356518 : cubeModes.m356518.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span238420 : cubeModes.m238420.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span199054 : cubeModes.m199054.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span80956 : cubeModes.m80956.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span41590 : cubeModes.m41590.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span185932 : cubeModes.m185932.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span28468 : cubeModes.m28468.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span24094 : cubeModes.m24094.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span355060 : cubeModes.m355060.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span236962 : cubeModes.m236962.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span118864 : cubeModes.m118864.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span197596 : cubeModes.m197596.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span79498 : cubeModes.m79498.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span184474 : cubeModes.m184474.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span66376 : cubeModes.m66376.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span180100 : cubeModes.m180100.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

end Seven.GateBits.cubeRows39
