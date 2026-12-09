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

namespace Seven.GateBits.cubeRows34

def input0 : Chunk := ⟨0,
      wordBlock 24 20 0x8e89d1153332ab6b13526b14e4d2a51ed2a624b0a706b0a72d173760173875a5c989a5ca12ca1a83ca1ab619db9019dc09654c45654c5b0eecc80ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : cubeModes.m14608.check models[7]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 32 0x3505734e08ee62c83398839da3241dc1922e2d56b15a3d2a62c173706aca94ea5c9a9d54a1115ca3219db83d61c190eecc5794ccc1aa06346e08e89d1153332ab6b12d5ae151ed2a5a378a706b0a760173875a5c94ed54a83ca1b9019dc45654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : cubeModes.m10234.check models[7]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 37 0x945ca198ecea05089d0953330a033312046e12346e2d942e36979436b6b14dad614ded2a4f281d51ad615b281d603b0a606b0a7631aa84ed5496c2339b4aca9b5a5ca03ca1a05ca1a9119cb950f1c05654c06654cce15c29aae13556b14e3d2a53478a72c17398ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : cubeModes.m98686.check models[7]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0xb1519cb830d6b830e1b83c56b90c25b91470b91c60bb540bc1a128c1a6a8c45361c4b0eec4b159c5a6a8c5e0eac5e16cc8e1acc9e3a5cc560bcc570bcc8616ccc318ccc710cce15ccdc16bd05794d46794d4819dd5a225d5e1acd5e2250558d90a33320a33b210e46c2ac7b23506b53507b54e0d2b4e0d6b519d6c51ed6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5ea11d20a32448a34448b900dec0c650c0c690c19320cc816bccc16b ++
      wordBlock 24 2 0xb0554bb15173⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : cubeModes.m203662.check models[7]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 59 0xb0654cb15174b1519cb834cab91466b91474bb30dac1e322c4668dc4d0e9c4d15cc4e15cc5a361c8e1aac8e794cc5361cc5713ccc153ccc313ccc31accc713ccd169cd8303cda205cdd169d063a2d4668dd4e1aad4e794d5a38506256906356908c8da08e8da1113b41153b429eae22ec4032ec54335a4054f580353578c5998065998c6705a4c706a4c7291747291b486bd519722059723859ab206a83d22a86d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : cubeModes.m203662.check models[7]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 39 0x35543359ecea98e21da10333b864cac0866ec0889dcc336104e89d05089d09533312346e2d942e35942e36b6b14ded2a4f281d5b281d606b0a623b0a720173874aca96c2339ac2339b4aca9b5a5ca03ca1a15ca1b950f1c05654c0e65429aae14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : cubeModes.m41824.check models[7]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 60 0xa9619dab50d9ab519cb83c16b83c56b83ce1b908deb9141eb950f1bb2448bb50d9c06654c1aa60c438d6c456a1c4e15cc5a2e1c5a6a5c5aae1cc570bcc5754cc5b0bcc6225cc8216cc842ecc8616cc881eccc118ccc22bccc310ccc32bccc56bccc7100558990558d90a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b519d6c51ed6c622a4862989062c8907601b57621b5872ad9875ad9988a5ea11ca0a11d20a32448a34448b900deb910dec19320ccc16b ++
      wordBlock 24 1 0x9abcd6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : cubeModes.m28702.check models[7]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 24 56 0xa950f1a961b4b83c66b83ce6b91474b950f1bb144cbb30dabb3446bb5444c0cb1ac1a685c1e322c4e15cc5a6a9cc554ccc5754cc881dccc313ccc31accc813ccd15ccd8303cdc32206256906356908c8da08e8da1113b41153b429eae229eb222ec54335a4054f48034f580353564c53578c5998c6705a4c706a4c7291747291b486bc9186bd519722059723859a92069ab206a86d22ab40daab419ac43691c45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : cubeModes.m28702.check models[7]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 59 0xa32159a34058a34098ab4118ab450bab454bab4d0bab50d9b9005eb91c60b91ca0ba30f2bb540bc191acc2c670c4378ac480eec62171c63171c6b0f2cc5654cc5754cc5794cc812bccc32bccc650cd5333cd916ccd9320cde225cec233cec3330558990558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9988a5e988adea11ca0a11d20a34448b900dec0c650c0c690ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : cubeModes.m79732.check models[7]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 57 0xa3544cab4d1ab91174ba30f1ba342eba346ebb544cc19666c1966ec1e322c226b1c2c333c452e1c5a6a9c6b6b1cc578ccc8713ccc713cce15ccd0233cd5333cd9226cda169ce0173cec303cec33306256906356908c8da08e8da1113b41153b429eae229eb222ec4032ec54335e4054f48034f580353564c53578c5998065998c6706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : cubeModes.m79732.check models[7]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 57 0xb15173b1519cb15d61b83c16b83c56b9005ebb1448bb30dec1a3a5c1a6a5c4b159c4d16cc5a0a8c5a6a5c5d16cc8c0eac8e794c9e1acc9e3a5cc5794cc812bcc8616ccc318cdc320d46225d4819d0558990558d90a33320a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a48622b0862989062c8907601b57621b5872ad9988a5ea11ca0a11d20a32448b900deb910dec0c650c0c690c19320c1a320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : cubeModes.m184708.check models[7]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 56 0xb0644cb15174b1519cb9105cb910e6b9145cb91474b91ce6bb040dbb144cbb30dac4b0dac4d15cc5a6a9c5d0e9c8e794c9e322cc5361cc5691cc8153ccc153ccc31accd169cd8226cd8303d0e1aad4678dd5e1aad5e205d5e3a206256908c8da08e8da1113b41153b429eb222ec54335a4054f48034f580353564c53578c5998065998c6705a4c7291747291b486bc9186bd519722059723859ab206a86d22ab40dac43691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : cubeModes.m184708.check models[7]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 52 0xab40caab4118ab454bb83c56b880eeb9005eb90ca5ba342ec4378ac456a1c4a0d9c4b0eec5d16cc63171cc5654cc5754cc5794ccc1aaccc22bcd5333cdc16bcdc320ce0235cec1730558990558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b54e0d2b4e0d6b519d6c51ed6c622a48622b086298907601b57621b5872ad9988a5ea11ca0a11d20a34448b900deb910dec0c690c19320ccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : cubeModes.m66610.check models[7]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 53 0xa961b4ba042eba046eba346ebb040dbb144cbb30dac452e1c5a2e1c636b1c6b6b1cc821dcc8713ccc1aaccc753cd0233cd0333cd5233cd8226cdd169cdd203ce0333cec173cec33306256906356908c8da08e8da1113b41153b429eb222ec4032ec54335e4054f48034f580353564c53578c5998065998c6705a4c7291747291b486bc9186bd519723859a9206a86d22ab40daab419ac43691c5a0e9c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : cubeModes.m66610.check models[7]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 53 0xbb4448c196a0c436a1c452a1c4816bc4b0eec4b159c5a0a8c5a361c5a3a5c5a6a5c5a6a8cc5161cc560bcc5654cc570bcc6225cc819dccc310ccc690cd9320cdd16ccde2250558d90a33320a33b210e46c10e56c2ac7b23506b54e0d2b4e0d6b519d6c622a4862989062c8907601b57621b5872ad9875ad9988a5e988adea11ca0a11d20a32448a34448b900deb910dec0c650c0c690c19320cc816bccc16b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : cubeModes.m27244.check models[7]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 54 0xc0c31ac1966ec1a6a9c1e322c43226c452a1c4c0eac4e0dac4e15cc5a2e1c5a6a9cc564ccc5754cc578ccc821dccc313ccc31accc613ccd15ccce15ccd8303cd9226cda169cdc322cdd16906256906356908c8da08e8da1113b41153b429eb222ec54335a40535e4054f580353564c53578c5998c6705a4c706a4c7291747291b486bc919722059723859ab206a83d22a86d22ab40daab419ac43691c45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : cubeModes.m27244.check models[7]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 36 0xab60caab650ac0919cc0966ec5b16135842e36e7944dcd2a4ddd614f081d604b0a7251737661aa9a82339b1a5c9b3acaa02ca1a930f1a9619dc01654c4b0eeccd15c05289d0a433310946e29bae13526b14e4d2a53678a624b0a72d17386dd54989a5ca12ca1ab619dc09654⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : cubeModes.m14122.check models[7]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 40 0x72995472999474699486b2b1948c2e972b9d988c6e988cee9a9c549ab2f1a1105ca3209da3450aa8358aa83ce1a864caa8650aab44caab458ab834cac432a1c43361c452e1c5a2a1c5a2e1c5a361ccc12a2ab6f12d5b5c2d5b6151edaa5a36ca705b6176002e875b5c94ed9494edaaa86d94b9001dc436ca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : cubeModes.m26758.check models[7]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 36 0x663aca686b0a6a31aa6a3b0a7a3aca82c333834b0aa43d61a45d61a7515cac5d61ad5d61af515cb15d61c8e794d06794d0e19dd0e794d4e794d5e1aa2556b1255ae125aae126b6b149ed2a4a378a4a3d2a4b478a6e01736ec17390ea5c90ed54929d54935a5cb5019dd880ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : cubeModes.m374086.check models[7]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 36 0x786acaac3d61d457942d942e35942e36b6b14ded2a4f281d5b281d606b0a623b0a7221717231aa7631aa96c2339ac2339b5a5ca03ca1a15ca1a9019da950f1b950f1c05654c0e654c4c0eac4e15ccce15c29aae13556b14e3d2a53478a72c173869d5498ea5cab219dc590ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : cubeModes.m216622.check models[7]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 60 0x9abad69b2a48ab4d0bab519cad5173ad5d61af515cb05d61b15173b8346eb838d6b8540bb90235b90425b908deb91460bb20d9c0c898c438d6c5a171c5a688c5a6b5c5e16cc9e1accc515ccc5333cc8816cc881eccc318cce15ccd916cd063a5d06794d463a5d46794d4e1acd4e794d5e1acd5e3a50558d90a33b210e56c2ab7b22ac7b23507b54e0d6b519d6c622b0862989062c8907601b5872ad9875ad9988adea11d20a32448a34448c0c690c19320ccc16b ++
      wordBlock 24 3 0x972c8898ca589a9a60⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : cubeModes.m199126.check models[7]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 60 0x9b4ada9b52039b5a5cab4d2aad515cad5d61af554cb151b4b15d61b35544b3554cb830e6b830eeb838d1b9081db9144cbb240dbb40dabb4403c0c32ac19674c4e15cc5a6a9c9e385cc5174cc6322cc8333cc842eccc153ccc173ccc813d0678dd0e19dd463a2d4678dd4819dd4e1aa06256906356908c8da08e8da1113b41153b429eb222ec54335a4054f48034f580353578c5998c6705a4c706a4c7291b486bd519723859ab206a83d22ab419ac45691c5a169 ++
      wordBlock 24 5 0x972ca19a96749abaf19b42039b4aca⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : cubeModes.m199126.check models[7]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 39 0x4e89d05089d0953330a033312046e12346e295ae12d942e35942e36b6b14ded2a4f281d52378a5b281d606b0a623b0a72217172b1717631aa84ed5496c2339ac2339b5a5ca03ca1a15ca1a9119cab519cb950f1c05654c0e654c4c0eac5e0eacce15c29aae13556b14e3d2a53478a869d5498ea5c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : cubeModes.m41662.check models[7]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 40 0x643aca683ae16a31aa6a3b0a783aca7a30f1834b0a8ac3338b4aca8ccd2a8f4b0aa45d61a55173a55ca1ac5d54ac5d61ad5d61b05d61b15d61c86794d0678ad06794d0e19dd0e794d1e1aad4678ad46794d4e7942556b1255ae125aae14a378a4a3d2a4b478a6e01736ec17390ea5c90ed54b7219dd990ee⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : cubeModes.m355132.check models[7]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 60 0x9ab3329abad69abae19abaf2ab454bab4d0bab4d18ac540bb06d54b1519cb3519cb830eeb9145eb91460b9946eba040bba346ec4516cc456a1c5a6a5c630eec6b171c8678ac8e19dc9e1accc515ccc5173cc5333cd0225cec233d0678ad0e15cd46225d463a5d4e1acd4e7940558d90a33b210e46c10e56c2ac7b23506b53507b54e0d2b4e0d6b51ed6c622a4862c8907621b5875ad9988a5e988adea11ca0a11d20a34448b910dec0c650c0c690c1a320ccc16b ++
      wordBlock 24 3 0x9a9a609a9d109a9d54⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : cubeModes.m237034.check models[7]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 60 0x9abd51aa31aaab4d2aaf515caf554cb3519cb3554cb83d61b880eeb9115cb91426b9144cb9942eba040dba30f1ba346ec450e9c6268dc636b1c8e19dc8e794c9e1aacc5333ccc153ccc173ccc322cd0226cd515ccd5174ce0233cec333d463a2d4668dd4e1aad5e1aad5e3a206356908e8da1153b429eae229eb222ec4032ec54335e4054f580353564c5998065998c6706a4c72917486bc9186bd519722059723859ab206a86d22ab419ac45691c5a0e9c5a169 ++
      wordBlock 24 2 0x9abaca9abaf1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : cubeModes.m237034.check models[7]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 60 0xb8540bb91460b91ca0bb20d9bb2448bb440bc4816bc5a688c5a6a5c5e0eac5e16cc86794c8c1aac9e1accc514bcc515ccc5794ccc310ccc318ccc650cd916ccd9320cde225d0e654d191acd1e3a5d46225d4e794d5a3a50558d90a33320a33b210e46c10e56c2ab7b22ac7b23506b53507b54e0d2b4e0d6b519d6c622a48622b0862989062c8907601b57621b5872ad9875ad9988a5e988adea11d20a32448a34448b910dec0c650c0c690c19320c1a320ccc16b ++
      wordBlock 24 4 0xb05d61b15173b3515cb8346e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : cubeModes.m197668.check models[7]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 60 0xb83ca1b83d22b900e6b900eeb90466b910e6b91426b9142eb9144cbb40dac0e654c19654c1966ec19674c1a0e9c1a691c1e322c433a2c9e1aac9e3a2cc578ccc8153cc8173cc822ecc8313ccc233cda169d0e15cd1e1aad4668dd4e19dd5e3a206256906356908c8da08e8da1113b41153b429eb222ec54335a40535e4054f580353564c5998c6705a4c706a4c7291747291b486bc9186bd519722059723859ab206a83d22ab40daab419ac45691c5a0e9c5a169 ++
      wordBlock 24 1 0xb3554c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : cubeModes.m197668.check models[7]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0xab4d18ab519cb830eeb83d61b91460b91ca0b9946eba042eba046ebb20d9bb4448c0c32bc4378ac456a1c480dec4816bc5e16cc62688c6b0f2c6b171cc515ccc5173cc5794cc8225cc832bcc8656ccc310cce15ccd0225cd5173cd9320cec3330558990558d90a333210e46c10e56c2ac7b23506b54e0d2b519d6c51ed6c622a48622b086298907601b57621b5872ad9875ad9988a5ea11ca0a11d20a32448a34448b910dec0c650c0c690c1a320cc816bccc16b ++
      wordBlock 24 1 0xab4d0b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : cubeModes.m79570.check models[7]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 56 0xa32ca1a3419aa3544ca8654cb880eeb900e6b91426ba30eeba346ebb240dc19654c1966ec226b1c29654c4c0dac4c0eac636b1c6b6b1cc5333cc8173cc821dcc8226ccc153ccc1aacd0226cd0333cd515ccd5174cec17306256906356908c8da08e8da1113b41153b429eae229eb222ec54335e4054f580353564c53578c5998065998c6706a4c7291747291b486bc919722059723859ab206a83d22a86d22ab419ac45691c5a169⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : cubeModes.m79570.check models[7]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨cubeModes.m14608,[input0]⟩,⟨cubeModes.m10234,[input1]⟩,⟨cubeModes.m98686,[input2]⟩,⟨cubeModes.m203662,[input3]⟩,⟨cubeModes.m203662,[input4]⟩,⟨cubeModes.m41824,[input5]⟩,⟨cubeModes.m28702,[input6]⟩,⟨cubeModes.m28702,[input7]⟩,⟨cubeModes.m79732,[input8]⟩,⟨cubeModes.m79732,[input9]⟩,⟨cubeModes.m184708,[input10]⟩,⟨cubeModes.m184708,[input11]⟩,⟨cubeModes.m66610,[input12]⟩,⟨cubeModes.m66610,[input13]⟩,⟨cubeModes.m27244,[input14]⟩,⟨cubeModes.m27244,[input15]⟩,⟨cubeModes.m14122,[input16]⟩,⟨cubeModes.m26758,[input17]⟩,⟨cubeModes.m374086,[input18]⟩,⟨cubeModes.m216622,[input19]⟩,⟨cubeModes.m199126,[input20]⟩,⟨cubeModes.m199126,[input21]⟩,⟨cubeModes.m41662,[input22]⟩,⟨cubeModes.m355132,[input23]⟩,⟨cubeModes.m237034,[input24]⟩,⟨cubeModes.m237034,[input25]⟩,⟨cubeModes.m197668,[input26]⟩,⟨cubeModes.m197668,[input27]⟩,⟨cubeModes.m79570,[input28]⟩,⟨cubeModes.m79570,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[7]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span14608 : cubeModes.m14608.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span10234 : cubeModes.m10234.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span98686 : cubeModes.m98686.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span203662 : cubeModes.m203662.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span41824 : cubeModes.m41824.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span28702 : cubeModes.m28702.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span79732 : cubeModes.m79732.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span184708 : cubeModes.m184708.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span66610 : cubeModes.m66610.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span27244 : cubeModes.m27244.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span14122 : cubeModes.m14122.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span26758 : cubeModes.m26758.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span374086 : cubeModes.m374086.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span216622 : cubeModes.m216622.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span199126 : cubeModes.m199126.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span41662 : cubeModes.m41662.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span355132 : cubeModes.m355132.Span models[7]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span237034 : cubeModes.m237034.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span197668 : cubeModes.m197668.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span79570 : cubeModes.m79570.Span models[7]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.cubeRows34
