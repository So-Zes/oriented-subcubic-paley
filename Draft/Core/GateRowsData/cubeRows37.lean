module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.cubeModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the cube elementary gate -/

namespace Seven.GateBits.cubeRows37

def input0 : Chunk := ⟨1,
      wordBlock 24 60 0xb111b4b15d61b35543b8344cb83c66b83ce6b900dab9081dbb4403c1946ec1a0a9c4668dc4c0eac4e15cc5a361c8e794c9e385cc5322cc5754cc8613ccc713ccc753cda205d0e19dd0e654d4e19dd5a385d5e1aad5e38506256906356908c8da08e8da1113b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c5998065998c6705a4c706a4c7291b486bd519722059723859a92069ab206a83d22a86d22ab40daab419ac43691c5a0e9c5a169 ++
      wordBlock 24 5 0x974203988cee9ab4469abcd1af5543⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m199270.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 56 0xa8ed2aab44caab450aab450bab458aab519cb83ce1b90233b9081eb9181eb91c60b9946eba046eba342ebb20d9bb50d9c438d6c45754c5a2a5c5a2e1c5a361c5aae1c626b5c6b171c6b6b1cc560bcc570bcc574bcc812bcc881dcc881ecd0173cd0333ce0333cec3330558990a333210e46c2ab7b22ac7b23506b53507b54e0d6b519d6c51ed6c622a486298907601b57621b5872ad9875ad9988a5ea11ca0c0c650cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m81172.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 60 0xaa31aab83ce6b900dab9081db90c66b91074b99444ba046eba30f1ba346ebb4403c0c12ac0cb1ac1946ec226b1c45ae1c4e0eac5a8c1c6268dc630eecc5613cc5753cc8169cc842ecc8713ccc813cce15ccd0173cd5174cda205ce0173ce0333cec30206256906356908c8da1113b41153b429eb222ec54335e4054f48034f580353564c53578c5998c6706a4c7291747291b486bd519722059723859a92069ab206a83d22a86d22ab40dac45691c5a0e9c5a169 ++
      wordBlock 24 5 0x974203990a66a8cd13a8ed2aa950f1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m81172.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 38 0xb86c54c0806ec0809dc0865405089d0953330a033312046e12346e2d942e35942e36b6b14f281d5b281d606b0a7221717631aa84ed54874aca96c2339ac2339b5a5ca03ca1a15ca1a9019db950f1c05654c0e654c480eecce15c29aae13556b14e3d2a53478a72c17398ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m41806.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 60 0xab44caaf454baf515caf540bb0554bb05d54b3554bb83448b83c16b83c56b83ce1b90235b91070bb30dec45754c4b159c5a0eec5a2e1c863a5c9e3a5cc570bcc881dcd8225cdd16cd063a5d46225d463a5d4678ad46794d5a225d5e1aad5e3a50558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b519d6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a34448b900deb910dec0c650c19320c1a320ccc16b ++
      wordBlock 24 1 0x9abc56⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m186148.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 24 60 0x9b02069b3adaa3268dad5173b151b4b83226b83c66b83ce2b91074b91226b91ce6bb0446c19a66c4d169c8e794cd8226cdc303cdd303d063a2d0e1aad1e385d463a2d46794d4819dd4e19dd4e794d5a205d5a385d5e20506256908c8da08e8da1113b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c53578c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22a86d22ab40daab419ac45691c5a169 ++
      wordBlock 24 2 0x9ab2f19ab446⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m186148.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 54 0x715a5c87554ba8650aa8ed2aaa3d2ab83cd6b83ce1b90235b9081eb9946eba046eba342ebb10dec29656c438d6c636b1c6b0f2c6b171c6b6b1cc570bcc881dcccb18cd5233cdc16bce0235ce0333cec3320558990558d90a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11d20a32448a34448b900dec0c690c1a320cc816b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m68050.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 57 0xa96d22b83ce6b90ce6b91074b930dab99444ba00eeba30f1ba346ebb0406bb1446bb3446c4a0e9c5a8c1c6268dcc5613cc5753cc815ccc8753ccc12accc613ccd169cd0233cdd203cdd303ce0233cec173cec33306256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f580353564c5998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m68050.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 59 0x9a9cd69ab2f2a8658aab44caab458ab83ce1b90235b9181ebb040bbb2448bb540bc01656c03656c432a1c43361c438d6c4e0eac5a2e1cc560bcc570bcc5754cc6225cc842ecc856bcc881dcc881eccc12bccc710cd916ccd9320cda225cdd16ccde2250558d90a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a4862989062c8907601b57621b5872ad9875ad9988a5ea11d20a32448b900deb910dec19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m28684.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 60 0xb83c66b83ce2b83ce6b900dab90ce6b91074b91ce6b930f1b950f1bb1406bb144cbb30dabb4403c0c12ac0e654c1a885c1c303c45ae1c4668dc4d0e9cc5753cc5754ccc169ccd169cd8303cda205cdc203cdc322cdd303cde20506256906356908c8da08e8da1113b429eae229eb222ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c7291747291b486bc9186bd519723859a92069ab206a83d22a86d22ab40daab419ac43691c45691c5a169 ++
      wordBlock 24 3 0xa34446a3450aab30da⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m28684.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 41 0x53685c53695c72dd5486d2f186d373976a1d976a9d989c2e989c6eab678ac5b2a1c5b36104a89d293ae135842e36e79451dd6152678a5b081d604b0a7251737661aa9a8233a02ca1a9619dc4b0ea05289d0a433310946e29bae13526b14e4d2a53678a624b0a72d17186dd54989a5ca12ca1ab619cc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m15562.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 31 0x2ac3332d03332d53332ec3333502334e042e51946e59946e5a046e5a342e6226b162965470565472979474678a87289d94889d94e81d97289d98881da11a5ca34b0aa83ae1a86b0ab83acac0cd2ac1aca1c43ca1c43d61c5aca1cc5d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m24310.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 53 0x9abcd6af540baf554bb3519cb9115cb9946eba30f2ba346ec5a361c63171c636b1c6b0f1c9e1aacd5173cd5233cd5333cec233cec333d0e1aad46225d4678ad4e1aa0558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900dec0c650c0c690c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m237178.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 54 0xa75543ac5d13ad5d61b35543b990eeba30eec1a303c43322c452e1c636b1c9e322cc5713cc8169cc8753ccc613cd0173cd5174ce0233cec302d1e1aad1e385d4668dd4e19dd4e79406256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m237178.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 42 0x991a5ca0cd2aa1aca1a8e0eaa8e19daa31aaaa3d2ab8846eb990eeb9942eba00eeba046eba30eec226b1c29654c62171c626b1c630eec6b6b1cd0173cd0333cd5233ce0173ce0233ce0333cec173cec233cec33328e7942c842e34842e34e794515d6159081d71e1aa863aca9602339a3acaaab0f1bab0f1c7515ccf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m119080.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 50 0xa8ed2aaa30f1b90ca5ba046eba346ebb50d9c191acc4378ac5a2a1c5a361c5e0eac5e16cc62171c626b5c6b0f1c6b171cc5654cc570bcc8616ccc650cd0173cd0333cd5233cec3320558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c622a48622b0862c8907601b57621b5872ad9875ad9988a5e988adea11d20b910dec0c650c0c690c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m79714.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 24 53 0xa22ca9a34446ba30f1bb240dbb5403c0c713c11674c19384c1a303c2c333c45753c5a385c6268dc630eecc5794cc819dcc8753cd0333cd5173cd5174ce0233cec30206256906356908e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c5998065998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22ab40daab419ac43691c45691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m79714.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 52 0xab44cab900f2b90ca5ba346ebb040bbb10debb1448bb30dec296b0c432a1c45361c5a225c5a361c5a3a5c626b1c636b1c6b171c6b6b1cc560bcc5654cc8159cc819dcc8616cd5173cd5333cdc16bcec173cec3320558d90a333210e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b087601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900dec0c650c19320⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m66592.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 24 50 0xba046eba30eebb3406c452e1c5a385c636b1cc5753cc8713cc8753ccc613ccc713ccd169cd0226cd0333cd5333cd8226cdd203ce0173ce0333cec30206256906356908c8da08e8da1113b41153b429eb222ec4032ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m66592.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 55 0x9abc56a8ed2aab44caab450aab458ab83c56b83ce1b90235b9181eb9946eba30f2ba342eba346ec1a3a5c2c333c438d6c5a361c626b1c63171c6b0f2c6b171c6b6b1cc540bcc570bcc8656cc881ecd5173cd5333ce0235cec2330558990558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b519d6c622a48622b0862989062c8907601b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900dec0c650ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m62218.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨1,
      wordBlock 24 57 0xab4543b9081db90c26b90ce6b91c66b91ce6b990eeba046eba30eeba342eba346ec1a303c226b1c45ae1c5a8c1c6268dc630f1cc5613cc815ccc819dcc842ecc8613ccc12accc169cd5174ce0233cec233cec30206256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f580353564c53578c5998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m62218.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 38 0x35aaa1599c6e729854729994746994746b8a94ea9d972a1d972b9d988a1d988c2e9a9c54a3209da3450aa8358aab44caab458ab834cab83ce1c0c12ac1a2a1c432a1c5a2a1c5a2e1c5a361cc53612ab6f12d5b6151edaa5a36ca705b61760033875b5c94edaaa86d94b9001dc436cacc802e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m236692.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 27 0x77201d9a3ceeaa3daaaac133ba302eba9c54c556f1c6b6f1c7209dcd5033cf470a2d5b5c34842e34e794515d6159081d5a36ca5a36f1705b6175e1aa76002e94ed9494edaa9a02339a3acac436cacf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m118594.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 36 0x94ea9d94eb9d972a1d972a9d972b9d988a1d988c6e988cee9a9c54a3209da3450aa8350aa8358aa8650aab44cab9105cc0c12ac1906ec1a2a1c452e1c5a2e1c5a361cc53612ab6f12d5b6151edaa5a36ca705b6176002e760033875b5c94ed94a86d94b90033c436cacc802e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m79228.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 38 0x72985472999494ea9d94eb9d972a9d988cee9a9c54a3209da8350aa864caa8650aab44caab450aab458ab9105cc1906ec432a1c43361c452a1c5a2a1c5a361cc5754ccc12a2ab6f12d5b6151edaa5a36ca5a36f1705b6176002e760033875b5c94ed94a86d94b9001dc436cacc801dcc802e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m66106.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 60 0x972ca59ac2339b4aca9b5ad9a45d54ab4d2baf5159af515cb05d61b3519cb8346eb8540bb900f1b90233b90235b9040bb91670b950f1bb440bc0c333c438d6c4e0eac5a688c5a6b5c8678ac9e1aacc5333cc6225cc815ccc8816cccb18cd9320cda225d4678ad4819dd4e1aad4e794d5a3a5d5e3a50558d90a33b210e56c2ab7b22ac7b23507b54e0d6b519d6c622b0862989062c8907601b5872ad9875ad9988adea11d20a34448b910dec0c690c1a320ccc16b ++
      wordBlock 24 3 0x76b816875d6c94eca8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m199108.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 60 0x8f4b1a96c233972ca19abacaa34d22a911b4a950f1a951b4ad5174ad5d61b15d61b8346eb838d1b90405b9081db910dab9144cb9146ebb240dbb4403c19654c19a66c45ae1c4668dc4c0eac5a691cc5169cc5173cc815cccc333cde302d1e3a2d4e794d5e385d5e3a206256908c8da08e8da1113b41153b429eb222ec54335a40535e4054f48034f580353578c5998c6705a4c706a4c7291b486bd519723859a92069ab206a83d22ab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m199108.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 28 0x1151711151732ac3332d03332d53332ec3334e042e51946e5a046e5a346e62965470579470678a72979474679487289d94889d94e89da34b0aa83ae1a83b0aa86b0aab4b0ab83acac0cd2ac1aca1c43d61cc5d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m24148.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0x9a92339a92359ab3329abae1ab4d20ab4d2aaf5159af554bb1519cb3519cb8346eb900f2b9946cba040bba046eba342ec5a0eec5a6b5c6b6b1c8e1aac8e794c9e1aacc515ccc5320cc819dcd5333d0678ad0e19dd4678ad4e19dd4e794d5e1ac0558990a333210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907621b5872ad9875ad9988a5ea11ca0a11d20a32448b900deb910dec0c650c0c690c19320ccc16b ++
      wordBlock 24 2 0x983ae1991ade⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m237016.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 59 0x972ca1999a669a9a4c9abacaa34d22ab4d2aac5d13ad5174af5543b8846eb9040db910dab9942eb99444ba040dba30f1ba342ec29674c4378ac5515cc6268dc636b1c9e384cc8226ccc322cd0226ce0333cec302d0e15cd4e19dd4e1aad5a385d5e38506256906356908c8da1113b41153b429eae22ec4032ec54335e4054f48034f580353564c5998065998c6706a4c7291747291b486bc919722059a92069ab206a83d22ab40dac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m237016.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m199270,[input0]⟩,⟨cubeModes.m81172,[input1]⟩,⟨cubeModes.m81172,[input2]⟩,⟨cubeModes.m41806,[input3]⟩,⟨cubeModes.m186148,[input4]⟩,⟨cubeModes.m186148,[input5]⟩,⟨cubeModes.m68050,[input6]⟩,⟨cubeModes.m68050,[input7]⟩,⟨cubeModes.m28684,[input8]⟩,⟨cubeModes.m28684,[input9]⟩,⟨cubeModes.m15562,[input10]⟩,⟨cubeModes.m24310,[input11]⟩,⟨cubeModes.m237178,[input12]⟩,⟨cubeModes.m237178,[input13]⟩,⟨cubeModes.m119080,[input14]⟩,⟨cubeModes.m79714,[input15]⟩,⟨cubeModes.m79714,[input16]⟩,⟨cubeModes.m66592,[input17]⟩,⟨cubeModes.m66592,[input18]⟩,⟨cubeModes.m62218,[input19]⟩,⟨cubeModes.m62218,[input20]⟩,⟨cubeModes.m236692,[input21]⟩,⟨cubeModes.m118594,[input22]⟩,⟨cubeModes.m79228,[input23]⟩,⟨cubeModes.m66106,[input24]⟩,⟨cubeModes.m199108,[input25]⟩,⟨cubeModes.m199108,[input26]⟩,⟨cubeModes.m24148,[input27]⟩,⟨cubeModes.m237016,[input28]⟩,⟨cubeModes.m237016,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span199270 : cubeModes.m199270.Span models[7]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span81172 : cubeModes.m81172.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span41806 : cubeModes.m41806.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span186148 : cubeModes.m186148.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input4 verified4).append (ModeRow.Span.leaf input5 verified5))

theorem span68050 : cubeModes.m68050.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span28684 : cubeModes.m28684.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span15562 : cubeModes.m15562.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span24310 : cubeModes.m24310.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span237178 : cubeModes.m237178.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span119080 : cubeModes.m119080.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span79714 : cubeModes.m79714.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span66592 : cubeModes.m66592.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span62218 : cubeModes.m62218.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span236692 : cubeModes.m236692.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span118594 : cubeModes.m118594.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span79228 : cubeModes.m79228.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span66106 : cubeModes.m66106.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span199108 : cubeModes.m199108.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span24148 : cubeModes.m24148.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span237016 : cubeModes.m237016.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.cubeRows37
