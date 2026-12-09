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

namespace Seven.GateBits.cubeRows43

def input0 : Chunk := ⟨0,
      wordBlock 24 55 0x988c2e988cee9abcd6af554bb81448b8340ab83c56b908deb910dcbb30d9c1aa60c45754c863a5cc4320cc560bcc570bcc5b0bcc881dccc16ad0e794d4678ad46794d5a3a5d5e1aad5e2250558990558d90a33320a33b210e46c10e56c2ab7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900deb910dec0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m186142.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 55 0x9b3206af5543b15173b8344ab91074b910f4b91ce6bb040dbb0446bb1406c19a66c5d0e9ccc12accc16accc613ccc713cd8226cd8303cdd203d0678dd0e19dd0e1aad4819dd4e794d5e20506256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a4054f580353564c53578c5998065998c6705a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m186142.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 53 0x9b3a5eb83c56b83ce1b90233b90c25b9946eba30f2ba342ebb10dec438d6c5a0a8c5a2a5c636b1cc570bcc5754cc842eccc16acd0235cd5333cec173cec332cec3330558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a34448b900dec0c650c0c690c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m68044.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 55 0xb90c66b90ce6b91674b91c66b9946eba042eba046ebb040dbb0446bb3406bb3446c11674c6b6b1cc5321cc5713ccc12accc613ccc753cccb1accd169cd8226cd8303cdd169cdd203cec17306256906356908c8da1113b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a86d22ab40daab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m68044.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 55 0x9abcd6ab450bab458abb10debb2448bb440bbb540bc06654c1aa60c438d6c4a690c5a2a1c5a2a5c5a2e1c5a361c5e16ccc5321cc560bcc570bcc5754cc6225cc881dcc881eccc710cccb18cdc320cdd16c0558d90a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900deb910dec0c690c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m28678.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 54 0xb8344ab838d1b83c66b83ce6b91074b930f1bb0446bb3406c0c693c4c0eac4e0eac5a8c1cc5321cc5613cc5753ccc12acccb1acd8205cd8303cdd16906256906356908c8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m28678.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 39 0x72d994976b9d989c6e989ceea1289dab60ddab64caab650ac5b16ec5b2a1c5b36104a89d09433312146e293ae135842e5b081d7251737661aa9a8233a9619db930f1c01654c4b0eaccd15c0a433310946e29bae13526b14e4d2a53678a624b0a72d17186dd54989a5ca12ca1ab619cc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m15556.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 37 0x855ca195aca1991a5ca0cd2aa8e19da9ed2aaa30eeaa31aab8846eb990eeb9942eb9946eba30eeba346ec226b1c29654c55173c6b6b1cd5173cd5233ce0173ce0333cec233cec33328e79434842e34e7944d081d4d5d61515d6171e1aa863aca9602339a02339a3acaaab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m119074.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 53 0xa940f2ab40d8ab450bb83ce1b8842eba346ec04690c4a159c4a690c5a2e1c630f1c6b0f2c6b171cc5654cc570bccc1aacd0235cd5333cdc16bce0233ce0235cec173cec2330558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b086298907601b57621b5875ad9988a5e988adea11ca0a11d20a32448a34448b900deb910dec0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m66586.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 47 0xba30eebb0446c226b1c433a2c452e1c45754c630f1c636b1c6b6b1cc4322cc5654cc8753ccc1aacd0173cd8303cdd203ce0173ce0233cec33306256908c8da08e8da1153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m66586.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 37 0x5a3c6e7298547620b186b371972a1d972a9d972b9d988a1d988c6e988cee9a9c54a8350aab450aab458ab834cab9105cc1906ec452a1c5a2a1c5a2e1ccc12a2ab6f12d5b5c2d5b6151edaa5a36ca5a36f1705b61760033875b5c94ed94a86d94b9001db90033c436cacc801dcc802e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m66100.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 16 0xb15d61d0e794d1e1aa255ae125aae126b6b14a378a4a3d2a6e01736ec17390ea5c90ed54b5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m354379.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 36 0x6ab0f17a30ee8ac3338b4b0a8f4b0aa55173a55ca1a7515cad5d61af515cb05d61b06d54b15173c8678ac86794c8e0eac8e19dd0e19dd0e1aad0e654d46794d4e19dd4e794255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c929d54b5019db7219d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m413428.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 37 0x6a3b0a7a3aca7ab0f1834b0a8f4b0aa43ca1a45d61a55173ad5171ad5173ad5d61af515cb15d61b3519cc8e794d05654d06794d0e19dd0e1aad4e7942556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m374062.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 60 0x9b2a589b4aca9b5a5cab519caf5159af515cb3515cb3554bb8346eb950f1b9946eba30f1ba30f2ba342ebb440bc0e654c4c16bc4e15cc5a688c6b6b1c9e1aacc515ccc6225ccc158cd5333cd916ccec332cec333d05794d0e654d46225d4e794d5e2250558990a33320a33b210e46c2ab7b22ac7b23506b53507b54e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b910dec0c650c1a320⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m255964.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 60 0x9ac2339b4adaa9019dac5d13ad5174ad5d61af554cb15d61b8346eb8846eb9040db9144cb9942eba040dba30f1ba346ec4e0eac6268dc636b1c86794c8c1aac8e794cc8303ccc322ccc333cd515cce0233d0678dd4668dd4678dd4e794d5e3a206256906356908c8da08e8da1153b429eae229eb222ec4032ec54335a4054f48034f580353564c5998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac43691c45691c5a169 ++
      wordBlock 24 1 0x999ae6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m255964.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 35 0x8f4b0aa43ca1a7515caf515cb05d61b15173b1519cb15d61c86794c8e794d05794d0678ad1e1aad46794d4819dd4e1aad4e7942556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m360940.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 41 0x686b0a783aca7a3aca80cd2a88ed2a8ac3338ccd2a8ec3338f4b0aa55d61a7515cac5d54ac5d61ad5d61b05d61b15173b3519cc86794c8e19dc8e794d06654d0678ad0e654d1e1aad46794d4e19cd4e794d5e1aa2556b1255ae125aae149ed2a4a378a4a3d2a6e01736ec17390ea5c90ed54935a5cb5019dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m356566.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 58 0x77289977289d95eca5972ca5972ca89a9a609ab0f29ab2329abadeac5d54ac5d61ad515cb8340ab8342eb838d6b900f5b90233b9946eba30f2ba342ec6b6b1cc540bcc5b0bcc881ecd0225cd5333cec233d0e19cd1e3a5d463a5d4678ad4e19dd5e3a50558990558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b51ed6c622a48622b0862c8907621b5875ad9988a5e988adea11ca0a11d20a34448b910dec0c650c0c690c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m238468.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 60 0x77281d7a30f17a3aca988ae6991a66991ae69a92349abaca9abae2ac5d53ad5174ad5d61b880eeb9081db9144cb91674b9942eba040dba346ec19a66c636b1c8678dc86794cc8226cc842eccc303ccc322cd5173ce0233d063a2d0e1aad463a2d4668dd4e19dd4e794d5e38506356908e8da1153b429eb222ec4032ec54335e4054f580353564c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m238468.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 60 0x9b2a589b4acaab4d20af5159af515caf554bb3554bb8342eb8344ab83816b838d6b8540bb90225b90235b9046ebb50d9c438d6c5a0e8c5a6b5c9e3a5cc5333cc5b0bcc8816ccc332cce15ccde225d1e1acd1e3a5d4678ad46794d5e3a50558990558d90a333210e46c10e56c2ab7b22ac7b23507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b5872ad9875ad9988a5e988adea11ca0a11d20a32448b910dec0c650c0c690c19320ccc16b ++
      wordBlock 24 3 0x76b816875d6c972ca5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m199102.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 60 0x9abae69ac2339b4adaa951b4ad5174ad5d61af5543af554cb15d61b8346eb838d1b9081db910eeb91226b9144cc1a321c1a691c1e322c45ae1c4668dc5e0eacc5333cc8226cc842eccc303ccc813cde302d0e19dd4678dd46794d4e19dd5a385d5e38506256908e8da1113b429eae229eb222ec54335a40535e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519723859ab206a83d22ab40daab419ac43691c5a0e9 ++
      wordBlock 24 2 0x988ae69ab231⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m199102.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 59 0x96c3b29a9a609b4a48ab4d2bab50d9ab519cb8340ab8344ab8842eb90225b9946eba042bba30eeba346ebb20d9bb2448c5e0eac6b6b1cc5221cc5321cc540bcc554bcc8816cc881dcc881ecce15ccd0333cd5233cd9320cec3320558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5e988adea11ca0a32448b900dec0c650c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m81004.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 60 0xab4d13ab519cb8346eb880eeb9046eb9081db9144cb9942eba30f1ba342eba346ebb240dbb4403c1e322c2268dc4e0eac5a68dc630f1c636b1cc5169cc5173cc5321cc8303cc842ecc881dccc173ccc233ccc322ccc813cd0173cd0226cda205ce017306256906356908c8da1113b41153b429eae229eb222ec54335e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a86d22ab419ac45691c5a169 ++
      wordBlock 24 4 0x9902339ab2319abae69b4ada⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m81004.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 36 0x29ab2153464a869c94cc332105089d09033309533310846e12046e2d942e35942e51ad6152378a5b281d606b0a623b0a84ed5496c2339ac233a15ca1a9119cab519cb950f1c05654c06654c4c0eacce15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m41638.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 57 0x729d54948c96972ca59ab2329b3acaa55ca1ab4d2bac5d61ad5173b15173b8340ab8342eb838d6b90235bb1448c1a6b5c863a5cc4320cc5221cc5333cc554bcc881ed06794d0e654d463a5d4678ad5a3a5d5e1acd5e3a50558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a4862989062c8907621b5872ad9875ad9988a5ea11ca0a11d20a34448b900dec0c650c0c690c19320c1a320⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m185980.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 55 0x988ae69b3adaa861b4ad0173ad5d61b15d61b838d1b910eeb930dabb0406bb144cbb3406c0c322c45174c4b0eec4d691c5a68dc8e794cc5333ccc173cdc322d4678dd4e794d5a385d5e38506256906356908c8da08e8da1113b41153b429eae229eb2235a4054f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m185980.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 59 0x9ac233a15ca1b90235b9040bb91448bb2448bb30debb440bbb50d9bb540bc0e654c1a325c42690c438d6c5a688c5a690c5a6b5cc5221cc540bcc6225cc8225cc8333cc881eccc158cce15ccd816bcd916ccd9320cdc16bcdd16ccde16c0558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a4862989062c8907601b57621b5872ad9988a5ea11ca0a11d20a32448a34448b900deb910dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m28516.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 57 0xb8344ab838d1b8544cb90446b9144cb930f1bb240dbb5444c0e654c19654c1a68dc1a691c1a6b1c1c322c45694c4a691c4e0eacc5173cc5321cc5333cc8303ccc233ccc302ccc322ccd169cd8226cd8303cdc302cdd203cde30206256906356908c8da1113b429eae229eb222ec4032ec54335a40535e4054f48034f580353578c5998c6706a4c7291747291b486bc9186bd519723859a92069ab206a83d22a86d22ab40dac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m28516.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 32 0x2d52332d53332ec3333502334e042e51946e5a342e5a346e62965470565470579470678a72979474679494e81d94e89d97281d97289d98881da34b0aa83ae1a86acaab4acab83acab91a5cc1aca1c43ca1c43d61c45d54c5ad61cc5d61cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m24142.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m186142,[input0]⟩,⟨cubeModes.m186142,[input1]⟩,⟨cubeModes.m68044,[input2]⟩,⟨cubeModes.m68044,[input3]⟩,⟨cubeModes.m28678,[input4]⟩,⟨cubeModes.m28678,[input5]⟩,⟨cubeModes.m15556,[input6]⟩,⟨cubeModes.m119074,[input7]⟩,⟨cubeModes.m66586,[input8]⟩,⟨cubeModes.m66586,[input9]⟩,⟨cubeModes.m66100,[input10]⟩,⟨cubeModes.m354379,[input11]⟩,⟨cubeModes.m413428,[input12]⟩,⟨cubeModes.m374062,[input13]⟩,⟨cubeModes.m255964,[input14]⟩,⟨cubeModes.m255964,[input15]⟩,⟨cubeModes.m360940,[input16]⟩,⟨cubeModes.m356566,[input17]⟩,⟨cubeModes.m238468,[input18]⟩,⟨cubeModes.m238468,[input19]⟩,⟨cubeModes.m199102,[input20]⟩,⟨cubeModes.m199102,[input21]⟩,⟨cubeModes.m81004,[input22]⟩,⟨cubeModes.m81004,[input23]⟩,⟨cubeModes.m41638,[input24]⟩,⟨cubeModes.m185980,[input25]⟩,⟨cubeModes.m185980,[input26]⟩,⟨cubeModes.m28516,[input27]⟩,⟨cubeModes.m28516,[input28]⟩,⟨cubeModes.m24142,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span186142 : cubeModes.m186142.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span68044 : cubeModes.m68044.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span28678 : cubeModes.m28678.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span15556 : cubeModes.m15556.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span119074 : cubeModes.m119074.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span66586 : cubeModes.m66586.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span66100 : cubeModes.m66100.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span354379 : cubeModes.m354379.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span413428 : cubeModes.m413428.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span374062 : cubeModes.m374062.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span255964 : cubeModes.m255964.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span360940 : cubeModes.m360940.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span356566 : cubeModes.m356566.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span238468 : cubeModes.m238468.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span199102 : cubeModes.m199102.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span81004 : cubeModes.m81004.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span41638 : cubeModes.m41638.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span185980 : cubeModes.m185980.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span28516 : cubeModes.m28516.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span24142 : cubeModes.m24142.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows43
