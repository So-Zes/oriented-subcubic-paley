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

namespace Seven.GateBits.cubeRows41

def input0 : Chunk := ⟨0,
      wordBlock 24 18 0x7467947626b198881dcc5d54cccd2a0620ea08c19c1111712ab33351e46e6296b162c65487589da32b0aa34a5cb91ae1c19ca1c1ad2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m63442.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 20 0x872aca94e89d98881d9ab233a11a5cb83ae1b91a5cc0cd2acc5d54cc5d61ccc15c06317308e0ee11117111519d2ab33351e46e62c65476278a87589d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m24076.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 17 0xb91a5cc0c654c5ad61cc5d54cccd2a0620ea06317311519d2ab33351e46e6296b162c65476278a87589da32b0aa34a5cc19ca1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m10954.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 36 0xa86d54b9081dc4378acc842ecd53334ecd545a323394e42e999ae1a9e0eec6b1733506b135a42e4e0d2a53578a86bd54988a5cb900f1cc815c05589d0a333310e46e2ac79435e42e4f581d519d61622b0a7291717621aa872aca9ab233a11ca1ab419cb910f1c0c654ccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m61984.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 37 0x66b17373519d834a5c8ccd5494ec2e9a92f1a1ad2aa3250aa9e0eeb11d61b1519dc192a1c296b1c8e0ee3506b14e0d2a4f481d729173988a5cab419db900f105589d0a333310e46e2ac79435e42e4f581d519d61622b0a729171872aca9ab233a11ca1ab419cc0c654c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m236458.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 25 0xaac0f1c2c654c7215c34842e34e79435e42e4f581d515d61519d6159081d622b0a72917175e1aa9a02339a3aca9ab233a11ca1ab419cbab0f1c0c654c5a0ea34e42e4d581d511d61862aca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m118360.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 34 0xb9105cccc12acd5333062aca08c99c111d61634a5c875a9d97278aa1ad2aa3250aa9e0eec296b1c6b1733506b14e0d2a7601aa988a5cb900f1cc815c05589d0a333310e46e2ac79435e42e4f581d519d61622b0a729171872aca9ab233a11ca1ab419cc0c654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m61498.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 41 0x5a0670948ca8c1a322c4568d391ae15a323366b17370519d94e42ea32d2aa860eeb1519dc0ca5cc43173c8e0ee29eae13506b135a42e4e0d2a4f481d53578a86bd54988a5c9a923305589d0a333310e46e2ac79435e42e4f581d519d61622b0a729171872aca9ab233a11ca1ab419cb910f1c0c654c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m179434.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 24 0x2556b126b6b12ac79435e42e49ed2a4a3d2a4f581d519d61622b0a6e0173729171872aca90ea5c935a5c9ab233a11ca1ab419cb5019db910f1c0c654c5a0eaccc15cd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m354340.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 39 0x2296b141ad2a6298b162ca54663173834a5ca32d0aa3445cb1519db3519dc196a1c1a32ac6b173c8e0eec9e0ee3506b14e0d2a53578a7601aa988a5cb900f1cc815c05589d0a333310e46e2ac79435e42e4f581d519d61622b0a7291717621aa872aca9ab233a11ca1ab419cc0c654c5a0eaccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m236242.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 38 0x62aca06357308c79408e8ee111d6111539d2abb332d581d51e66e622d2a6298b162ca5466b173875c9d8ecd54a116b1b3519dc0ca5cc196a1c1a32ac9e0ee3506b14e0d2a988a5cb900f110e46e2ac79435e42e4f581d519d61622b0a7291717621aa872aca9ab233a11ca1c0c654ccc15c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m179380.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 38 0x715a5c74e89d75089d77289d991a5ca1946ea1aca1a8cd2aa9ed2aaa30f1aa3d2ab8846eb9946eba042eba046eba346ec226b1c2c333c55173c626b1c63171c6b171cec33328e7942c842e34842e34e7944d081d515d6159081d71e1aa75e1aa863aca9602339a02339a3acabab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m314932.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 35 0x6a3aca7a30f18ac3338f4b0aa55d61a7515cac5d61ad5173b05d61b3519cc8378ac8e0eac8e794d06794d1e1aad46794d4819dd5e1aa2556b1255ae125aae126b6b149ed2a4a3d2a4b478a6e01736ec17390ea5c90ed54929d54935a5cb5019db7219dd880eed990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m419908.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 44 0x77289d95aca196c23397219d98846e988a5d988add9902339ab0f19ab2319b4aca9b5a5ca3289da83d21a8cd2aa9019da9119ca950f1aa3d2ab8340ab880eeb90233b9081db910dcba00eeba042eba30f1c06654c0e654c29654c2c333c45694c4c0eac5e0eac62171c626b1c630eec6b171c6b6b1cc5221cc881dcd0333ce0233cec233⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m80923.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 58 0x77289d7ab8d698846e9ab2319ab2329b4a58ab519cad5d61b3554bb90235b9181eb9946cba30f2ba346ebb50d9bb540bc636b1c6b0f1c6b0f2c6b6b1c8e1accc881ecd5173cd5233ce0333cec333d06654d46225d4678ad4e794d5e3a50558990a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907601b5872ad9875ad9988a5e988adea11ca0a32448b900dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m258070.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 58 0x991ae69a96749ac2339b4adaad5174ad5d61b35543b8344ab8846eb9081db990eeba30eeba342ebb4403bb5403c226b1c4c0eac630eec8e1aacc5321cc554ccda205ce0173cec333d1e385d4668dd4e19dd5e1aad5e38506256906356908c8da08e8da1113b41153b429eb222ec4032ec54335e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m258070.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 41 0x74e89d77289d855d6185ad6195aca1983ae1991a5ca1946ea8cd2aa9ed2aaa3d2ab8846eba00eeba042eba346ec226b1c55173c556b1c626b1c63171c6b171cd5171cd5233ce0233cec173cec233cec33328e79434842e34e7944d081d4d5d61515d6171e1aa863aca9602339a02339a3acaaab0f1bab0f1cf515c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m139972.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 37 0x58e81d745894955233955ca1cc332104e89d05089d0a033310846e12346e2d942e4dad614ded2a5b281d623b0a7631aa84ed54874aca96c2339b4aca9b5a5ca03ca1a05ca1a9119cb950f1c0e654c4c0eac4e0ea29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m100606.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 36 0x729d5474681476042e7621b17a3aca8ec33394ec9497219d98846e988add9a82339a96549ab2319b3acaa3289da3444aa55ca1a83d21a9619dad0173b1519cb8340ab9081db930f1c1a321c45694c4b0eec5aae1c8c0eac9e1aacc5321cc881dd0e794d1e1aad4678ad4819d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m185899.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 40 0x6a3b0a7a30f17a3aca88ed2a8ac3338ec2338f4b0aa45d54a55ca1ac5d54ac5d61ad5d61af515cb05d61b06d54b1119cb15173c8e794d05654d0678ad0e654d4678ad46794d4e19dd4e7942556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ed54929d54935a5cb5019dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m363046.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 56 0x76042e77289996ac9097268898846e9ab2319ab2329ab6569b3adeaf515cb3554bb8344ab90233b9946cba042ebb10debb30dec438d6c5d16ccc881ecd0333cd5233cec332d05654d46225d463a5d4678ad4e1ac0558990558d90a33320a33b210e56c2ac7b23507b54e0d2b4e0d6b519d6c51ed6c622a486298907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900deb910dec0c650c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m244948.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 55 0x988add991ae69b0205ad5174ad5d61af5543b930dab99444ba00eeba30f1bb0446bb1446bb3446c630eec636b1c8e1aacc554cccd169cd0333ce0333cec302d0e654d463a2d46794d4819dd5e38506256908c8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c5998065998c6706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab419ac43691c5a0e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m244948.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 60 0xa961b2af515caf554bb06d54b15d61b3554bb81448b8340ab8344ab8540bb90233b90235bb20d9c1a325c42690c438d6c4a690c4b0eec5a0e8c5e0eac8e794c9e3a5cc6225cc881dccc16acdc320cdd16cd05654d06654d4678ad5a225d5e1acd5e225d5e3a50558d90a33320a33b210e46c2ab7b22ac7b23506b53507b54e0d6b519d6c622a48622b0862989062c8907621b5872ad9875ad9988a5e988adea11ca0a11d20a32448b900dec0c650c19320ccc16b ++
      wordBlock 24 1 0x9b3ade⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m205582.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 59 0x9b3ada9b4adaad5d61af4543af5543b111b4b15174b15d61b8344ab838d1b930f1bb3406bb4403bb5403c19444c4d15cc5d0e9c8e1aac8e794cc4322cc5321cc554ccdd203d4e19dd4e1aad5e205d5e38506256906356908c8da08e8da1113b41153b429eae22ec54335a40535e4054f48034f580353564c5998065998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a83d22a86d22ab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m205582.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 59 0x9ac233a9ed2ab838d6b90235b950f1ba042bba042eba046eba342ebb2448bb540bc2c333c42690c438d6c626b5c6b0f2c6b171c6b6b1cc5221cc554bcc881dcc881eccd16ccd0233cd5233cdc16bce0333cec233cec3320558990558d90a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900dec0c650c19320c1a320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m87484.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 60 0xa96d22b838d1b8846eb90233b9081db930dab99444ba30eebb240dbb3406bb4403c0a691c0c693c2268dc2c333c4b0eec630eecc5321cc554ccccb1accd15cccd169cce15ccd0333cd5233cdd203ce0173ce033306256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335a40535e4054f48034f580353564c5998c6705a4c706a4c7291747291b486bd519722059723859a92069ab206a83d22a86d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m87484.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 35 0x57689d59b0ee6a4b0a86d6b18ed33397619da52d61b3619dc9b0eed097942d842e35842e4f081d7661aa9682339a82339b3acaa02ca1a9619dccd15c05289d0a433310946e29bae13526b153678a624b0a72d17172d17386dd54989a5ca12ca1ab619cc09654c5b0ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m192460.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 27 0x11517311519c2ac3332d52332d53333502334e042e51946e5a342e5a346e62965470678a72979474678a7626b187289d94e81d94e89d98881da11a5ca34b0aa86acab83acac1aca1c45ca1c45d54cccd2a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m201208.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 28 0x10e1aa11519c2ac3332d53332ec33335023351946e59942e59946e5a046e5a342e6226b170565470665472965474678a87289d94889d97281d97289da11a5ca83ae1a86acaab4b0ac0cd2ac1aca1c43d61c45d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m83110.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 21 0x6226b170678a72c173869d5487289d98ea5ca34b0aab219dab4acab91a5cc1aca1c590eec5aca1cccd2a05115c10c1aa3552334e342e74579498e81dcc3d61⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m43744.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m63442,[input0]⟩,⟨cubeModes.m24076,[input1]⟩,⟨cubeModes.m10954,[input2]⟩,⟨cubeModes.m61984,[input3]⟩,⟨cubeModes.m236458,[input4]⟩,⟨cubeModes.m118360,[input5]⟩,⟨cubeModes.m61498,[input6]⟩,⟨cubeModes.m179434,[input7]⟩,⟨cubeModes.m354340,[input8]⟩,⟨cubeModes.m236242,[input9]⟩,⟨cubeModes.m179380,[input10]⟩,⟨cubeModes.m314932,[input11]⟩,⟨cubeModes.m419908,[input12]⟩,⟨cubeModes.m80923,[input13]⟩,⟨cubeModes.m258070,[input14]⟩,⟨cubeModes.m258070,[input15]⟩,⟨cubeModes.m139972,[input16]⟩,⟨cubeModes.m100606,[input17]⟩,⟨cubeModes.m185899,[input18]⟩,⟨cubeModes.m363046,[input19]⟩,⟨cubeModes.m244948,[input20]⟩,⟨cubeModes.m244948,[input21]⟩,⟨cubeModes.m205582,[input22]⟩,⟨cubeModes.m205582,[input23]⟩,⟨cubeModes.m87484,[input24]⟩,⟨cubeModes.m87484,[input25]⟩,⟨cubeModes.m192460,[input26]⟩,⟨cubeModes.m201208,[input27]⟩,⟨cubeModes.m83110,[input28]⟩,⟨cubeModes.m43744,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span63442 : cubeModes.m63442.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span24076 : cubeModes.m24076.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span10954 : cubeModes.m10954.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span61984 : cubeModes.m61984.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span236458 : cubeModes.m236458.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span118360 : cubeModes.m118360.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span61498 : cubeModes.m61498.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span179434 : cubeModes.m179434.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span354340 : cubeModes.m354340.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span236242 : cubeModes.m236242.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span179380 : cubeModes.m179380.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span314932 : cubeModes.m314932.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span419908 : cubeModes.m419908.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span80923 : cubeModes.m80923.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span258070 : cubeModes.m258070.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span139972 : cubeModes.m139972.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span100606 : cubeModes.m100606.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span185899 : cubeModes.m185899.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span363046 : cubeModes.m363046.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span244948 : cubeModes.m244948.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span205582 : cubeModes.m205582.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span87484 : cubeModes.m87484.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span192460 : cubeModes.m192460.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span201208 : cubeModes.m201208.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span83110 : cubeModes.m83110.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span43744 : cubeModes.m43744.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.cubeRows41
