module

public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4Rev elementary gate -/

namespace Seven.GateBits.doubleK4RevRows4

def input0 : Chunk := ⟨1,
      wordBlock 24 52 0x72c6ce77191377191a77231898d91398e91a99b4a9a14629a9b2a8ab3366b819abb844f5b86b4cb89918c0aa34c0bda2c0c71ac5c1abcc235ece448dd0c435d456d10558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506663507614e0c8d5307615311135998a859d87072911372a0667468ca86a066970761972318988b13ab1113ab32a8ab408db83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4RevModes.m61564.check models[12]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 60 0x98ab1998b3ac99b485a9b3acab32acab40aeac33acb818f2b819a2b840ceb8414bb846f2b8982bb8c435c0aba3c256f2c5d872c5d9a2c6d8f2c9d246cc44d1cc4559cc4595d0a035d0c033d446f2d456d6d458f205583305694b0a322e10b5a510d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0d702c5a1a5cc52d6 ++
      wordBlock 24 1 0x98a1a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4RevModes.m22198.check models[12]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 56 0x8eb460970766970d4c98b43599aa7499b4a9a54035ac3da2b344a9b844f5b845a8b89913b8991ab8c435c0aa34c0aba3c0d7a2c12a74c5d993c6d913cc235ecc45a9ce221ece44a8d0c02bd456d10558700a32a810e518298b9429c08d2ec4703506663507614e0c8d4e0cca530761531113598b945998a872a06672e5187468ca868cca86a066970761972318988b13988b94ab1113ab32a8ab408db83561c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4RevModes.m22198.check models[12]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0x988b91988bac98ba2b98bb0399b48199b485a09daca1162eab4b4bac33acb33485b818f2b819a2b834d1b83bacb84595b84bacb9b481c0abacc0ca33c0dd95c256f2c6d903c9a1a5cc22cecc44d1cc4559ce52d6ced244d0c033d446f2d456f2d458f20558330a322e0a6a8110b5a510d70210e41d29ea4429ea8135462e35694b4e52d6535681535702621c1d622a33626a817290d674694b86bd0298aa3398b5a5a11c1da13c44ab414bc0c62ec5a1a5cc52d6 ++
      wordBlock 24 1 0x9889a2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4RevModes.m9076.check models[12]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 58 0x988ba399aa7499b4a9a54035ab414eab42a8ab4aa9ac1d95ac3da2b346a9b83b63b84595b845a9b84b4cb8991ab9b4a9b9c4a9c0aa34c0c629c0ca2bc246cec5a9a2c5c1abc5d195c6d870c9aa74cc2366d0a035d0c02bd0c435d45394d456d10558700a32a810e51829c08d2e8cca2ec4703506664e0c8d4e0cca5307615311135998a859d87072911372a06672e5187468ca86a0669707619723189732a8988b13ab1113b83561c5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4RevModes.m9076.check models[12]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 56 0x73216397336398aba298e90299b481a16b59a99195ab6b59ac33acb33485b82b59b83563b86b59c5c0abc5c1acc9a1a5c9d244cc1daccc45acce4435ced244d0a01ed0c033d458f2053c440558330a322e10b5a510e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4RevModes.m60106.check models[12]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 51 0x77191377231897691a98b42999aa7499b4a9a9b266a9b2a8ab3366ac3da2b83563b8454cb8991ab8c435c0c629c6d913cc2366cc23a2ce44a9d0c435d446ce0558700a32a810e51829c08d2ee5183506663507614e0c8d530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669723189732a8988b13988b94ab1113ab32a8ab408dc5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4RevModes.m60106.check models[12]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 57 0x98a03398a1a599b48199b485a9b3acac3da5b33485b81195b833acb840ceb846f2b8982bc12b59c5c1acc5d883c6c0cec6d903c9a1a5c9d246cc45acced244d0c02ed0c033d456d6d456f2053c440558330a322e0a6a8110d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da1462eab414bb835a5c0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4RevModes.m20740.check models[12]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 52 0x98a21e99aa7499b4a9a54035ab191aab3366ac3da2b344a9b8454cb845a8b846ceb89913b8c435c0aba2c0aba3c246cec5c6a9c5d993c6d913cc2366cc454cd0c02bd446ced456d10558700a32a810e518298b9429c08d2ee5183506663507614e0c8d53076153111359d87072911372a0667468ca868cca86a0669707619732a8988b13ab1113ab32a8ab408db83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4RevModes.m20740.check models[12]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 53 0x9885a59889a2988b9198b5ac99b485ac3dacb819abb839a2b8454bb845acb84b4bb84bacc0cbacc256f2c5c1acc5d881c5dc44c5dd95c6d903c9a1a5cc23a2cc2da2cc5cf2d456f205583305694b0a322e10d70210e41d29ea4435462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa33a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4RevModes.m7618.check models[12]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 50 0x988ba298b9a299aa7499b4a9ab1b13ab3366ab434cac1d95ac3da2b81ad1b839a2b83b63b8454cb89913b8991ab8c435b9b4a9c0c629c0d710c5cc74c5d993c5dd94c6c0cec6d913c9aa74cc2366d0c435d446cad446ce05587010e51829c08d2ec4703506664e0c8d530761531113598b945998a872911372a0667468ca868cca86a0669723189732a8988b13ab408dc5a066cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4RevModes.m7618.check models[12]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 34 0x6ee2ceb73963d9c475d9d595210b633286d1458da2782b63786b4c808d958b0b4c8b2b63ac1d95ac3da200bda2016b4c0256d1250d4c258d9526c0ce4991954a101e4b0b4c4b0b636c1d956e221e9087a290a0359286ce932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4RevModes.m7132.check models[12]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 35 0x6ea31e93211eb718abb7468ed9aa63d9c475d9c595210b634206ce786b4cac1d95ac3da200bda2016b4c0256d1250d4c25402b258da226c0ce4991954a0ad14a101e4b0b636c1d956e221e9087a290a01e90a0359286ce9286d1932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4RevModes.m2758.check models[12]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 35 0x6ea31e93211eb53363b718abb7468ed8d995d9aa63d9c475d9d9954206cea54035d0c02bd456d100bda2016b4c0256d1250d4c254035258d95258da226c0ce4991954a0ad14b0b4c4b0b636c1d956e221e9087a29286ce9286d1932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4RevModes.m1300.check models[12]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 46 0x2a402b2a40ce2b0b4c2b0b632c0d952c0da22e44353407a23446ce4c0d4c4c1d955087a250901e5091955286ce52d6d1580ad1580b63609d95612b63616b4c70901e70919570a01e73216375221e850d4c852035852163858d95858da29406ce9406d195221e982b63a0bda2a246cea99195aa402baa40cec12b63c256d1c52035c52163c5402bc6c0ce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4RevModes.m65776.check models[12]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 49 0x2a0ad12a40ce2b0b4c2b0b632b6b4c2c0da22e44353446ce4c0d4c4c0d954c1d955087a25091955286ce5286d152d6d1580b4c58982b609d95612b63616b4c70901e70919570a01e70a03573216375182b850d4c852163858d95858da29406d1982b63a09d95a0bda2a246cea99195aa101eaa102baa402bb8c435c12b63c246cec256d1c52035c5402bc54035c6c0cece221e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4RevModes.m26410.check models[12]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 30 0x7462ce973963a09d95a13b63a246cea99195b83b63c12b63c246cec54035c5ada2c5dd95c6c0cecc4d4ccc55952c6d4c585ad170a435aa121eb8c82bc25ad1ce24350a5ad110b7a229819535482b4e121e5301638680ce98a435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4RevModes.m13288.check models[12]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 51 0x208d95410b638206ce2a40352b0b4c2b0b632b6b4c2c0d952c0da22e44353407a23446ce4c0da24c1d9550901e5091955286ce5286d152d6d1580ad158982b609d95612b63616b4c70901e70a01e73216375221e850d4c852035852163858d95858da285bda29406d1980ad1982b63a09d95a0bda2a246cea99195aa402baa40ceb8c435c12b63c246cec256d1c5402bc6c0cece221ece4435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4RevModes.m6970.check models[12]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 47 0x699195a6c0ced321632a402b2a40ce2b0b632b6b4c2c0d952e44353406ce3406d14c0d954c0da250901e5091955286ce5286d1580b63609d95612b63616b4c70901e70a035732163852035852163858d9585bda29406ce95221e980b4c980b63a09d95a0bda2a246cea99195aa101eaa402bb8c435c12b63c246cec256d1c5402bc54035c6c0cece221ece4435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4RevModes.m2596.check models[12]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 51 0x208d95410b636991958206cea6c0ced321632a40ce2b0b632c0d952c0da22e44353406d13407a23446ce4c0d4c4c1d955087a250901e50902b5091955286ce52d6d1580b4c580b6358982b609d95612b6370902b70a01e70a03573216375221e850d4c852035852163858d9585bda29406ce9407a295221e980ad1982b63a09d95a246cea99195aa402bb8982bc12b63c246cec6c0cece221e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4RevModes.m1138.check models[12]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 59 0x9885a598b9a29a8ad1a14b4ca5414ba8414bab3306ab3b03ab4b4bab4b4cb33485b83bacb84b4cb84bacb94435c0c6f2c0cbacc0cc35c0d791c5cdacc5d883c5dc44c9d244c9d246cc2cf2cc2da2cc43accc5cf2d456d6d456f20558330a322e0a6a8110b5a510e41d29ea4435462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0d702c5a1a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4RevModes.m183982.check models[12]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 59 0x98a91a98b5a898b5a99aaa74a14a74a14b4ca14c35a14c74a346a9a840ceab4035b33561b346a9b839a2b844f5c0c629c0d711c0d791c0dc35c1aa74c5a9a2c5d195c5d993cc2da2cc44f5cc4548cc5274cc5d95d0c02bd446ced453940558700a32a810e51829c08d2ec4703506664e0c8d4e0cca531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619732a8988b13ab1113ab32a8ab408db83561c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4RevModes.m183982.check models[12]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 60 0x98d83398e9039a8ad1ab0b63ab3b03ab40aeab4b4cab6b59b33485b3414bb839a2b83bacb84bacc0cbacc0cdacc0d791c58da5c5a9a2c5bdacc5c0abc5cdacc9a1a5c9d244cc0da5cc1daccc2da5cc5cf2d0a1a5d446f2d458f2053c440558330a322e0a6a8110b5a510d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4498b5a5a11c1da13c44a1462eab414bc0aa33c0c62ec5a1a5cc52d6 ++
      wordBlock 24 5 0x8ebc448ebd0297330697590398ab19⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4RevModes.m65884.check models[12]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 60 0x97691a98d9139aaa74a1474ea14c35a16b4ca346a9ab6b4cac3da2b334a8b334a9b346a9b839a2b83b63b844f5b86b4cc0aba3c0bda2c0c629c0d711c5ada2c5bda2c5d993c9aa74c9d274cc1d95cc2366cc4d4ccc52f0cc5595d0c02bd0c435d456d10558700a32a810e518298b9429c08d2ec4702ee5183506664e0c8d531113598b945998a859d87072911372a0667468ca868cca86a066970761972318988b13ab1113ab32a8ab408dc5a066c5c08dcc5394 ++
      wordBlock 24 2 0x808b13808da2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4RevModes.m65884.check models[12]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 60 0x97234c9732ac9a8ad1a14632a16b59a33d02ab32acab32aeab4103ab6b59b3414bb80b4cb82b59b844d1b86b59c09dacc0c632c0d716c0d791c5bdacc5d873c9a1a5c9d244c9d246cc0da2cc1daccc44f5d0c435d458f205583305694b0a322e0a52d60a6a8110b5a510d70210e41d29ea4435462e35694b4e1c1d4e52d6535681621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da1462eab414bb835a5c0aa33c0c62ec5a1a5cc52d6 ++
      wordBlock 24 2 0x76182b870d4c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4RevModes.m61510.check models[12]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 60 0x808da2870c8d9722a897235e97691a98d9139aaa74a14629a1474ea16b4ca54035ab3366b334a9b344a8b819abb835a8b844f5b86b4cc0c71ac0d71ac0d7a2c1aa74c1c6a9c5c075c5d993c9d274cc0da2cc235ecc3da2cc44cdcc4548cc52d0d456d10558700a32a810e518298b9429c08d2ec4702ee5183506664e0c8d4e0cca531113598b945998a872911372a06672e5187468ca868cca86a0669723189732a8988b13988b94ab1113b83561c5a066c5c08d ++
      wordBlock 24 1 0x808d95⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4RevModes.m61510.check models[12]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 60 0x76182b8ebd0297076297216398b3aca13d62a14632a14672a1474eab1116ab1163b33485b3414bb818f2b833acb840ceb94435c0aa19c0d791c5c08bc5c08ec5d843c5d873c5d883c9a1a5cc234ccc44d1cc4559cc4595d456f2d458f2053c4405583305694b0a322e0a52d610b5a510d70210e41d29ea4435462e35694b4e1c1d4e52d6535681621c1d622a33626a817290d674694b86bd0298aa3398b5a5a1462eab414bb835a5c0aa33c0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4RevModes.m22144.check models[12]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 58 0x97336698a31898b4359ab460a13c74a1461ea14629a1474ea54035ab191aab3366ab46a9b334a9b819abb840ceb844f5b845a8c0aa2bc0aba3c0c629c5aa74c5c4a9c5d993cc2163cc235ecc44f5cc45a9d0a035d446ce0558700a32a810e518298b9429c08d2ec4702ee5183506663507614e0c8d4e0cca530761598b945998a859d87072911372a06672e5187468ca868cca86a0669707619732a8988b13988b94ab1113b83561c5c08dc5d870⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4RevModes.m22144.check models[12]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0xa13d62a14b4ba14b4ca54035ab115eab1b59ab32acab3306ab40abb33485b819a2b84595b84bacc0aa19c0ab19c0ca33c0cbacc0d791c5ada2c5c08bc5c1abc5cdacc5d873c9a1a5c9d246cc22cecc234ccc44d1cc5d95d0a035d446f2d456d6d456f2d458f2053c4405583305694b0a322e0a52d610b5a510e41d29ea4429ea8135694b4e1c1d4e52d6535681535702621c1d626a817290d686bc4486bd0298aa3398b5a5a13c44a1462eab414bc0d702c5a1a5 ++
      wordBlock 24 4 0x9889a2988baca1162ea11c2c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4RevModes.m9022.check models[12]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 60 0xa11c74a13c74a54035ab3366ab4b4cb334a9b346a9b819abb83b63b844cdc0aa34c0c629c0d71ac0d791c0d7a2c5a870c5c0abc5cc74c5d195c5d993c5d9a2c9a266cc44cdcc44f5cc4548cc52d0cc52f0cc5595cc5d95d0c02bd456d10558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506664e0c8d5307615311135998a859d87072911372a06672e5187468ca868cca86a066970761972318988b13ab1113ab32a8ab408db83561c5c08dcc5394 ++
      wordBlock 24 4 0x98b9a298ba2b9aaa74a11a2b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4RevModes.m9022.check models[12]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4RevModes.m61564,[input0]⟩,⟨doubleK4RevModes.m22198,[input1]⟩,⟨doubleK4RevModes.m22198,[input2]⟩,⟨doubleK4RevModes.m9076,[input3]⟩,⟨doubleK4RevModes.m9076,[input4]⟩,⟨doubleK4RevModes.m60106,[input5]⟩,⟨doubleK4RevModes.m60106,[input6]⟩,⟨doubleK4RevModes.m20740,[input7]⟩,⟨doubleK4RevModes.m20740,[input8]⟩,⟨doubleK4RevModes.m7618,[input9]⟩,⟨doubleK4RevModes.m7618,[input10]⟩,⟨doubleK4RevModes.m7132,[input11]⟩,⟨doubleK4RevModes.m2758,[input12]⟩,⟨doubleK4RevModes.m1300,[input13]⟩,⟨doubleK4RevModes.m65776,[input14]⟩,⟨doubleK4RevModes.m26410,[input15]⟩,⟨doubleK4RevModes.m13288,[input16]⟩,⟨doubleK4RevModes.m6970,[input17]⟩,⟨doubleK4RevModes.m2596,[input18]⟩,⟨doubleK4RevModes.m1138,[input19]⟩,⟨doubleK4RevModes.m183982,[input20]⟩,⟨doubleK4RevModes.m183982,[input21]⟩,⟨doubleK4RevModes.m65884,[input22]⟩,⟨doubleK4RevModes.m65884,[input23]⟩,⟨doubleK4RevModes.m61510,[input24]⟩,⟨doubleK4RevModes.m61510,[input25]⟩,⟨doubleK4RevModes.m22144,[input26]⟩,⟨doubleK4RevModes.m22144,[input27]⟩,⟨doubleK4RevModes.m9022,[input28]⟩,⟨doubleK4RevModes.m9022,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[12]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span61564 : doubleK4RevModes.m61564.Span models[12]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span22198 : doubleK4RevModes.m22198.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span9076 : doubleK4RevModes.m9076.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span60106 : doubleK4RevModes.m60106.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span20740 : doubleK4RevModes.m20740.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span7618 : doubleK4RevModes.m7618.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span7132 : doubleK4RevModes.m7132.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span2758 : doubleK4RevModes.m2758.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span1300 : doubleK4RevModes.m1300.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span65776 : doubleK4RevModes.m65776.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span26410 : doubleK4RevModes.m26410.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span13288 : doubleK4RevModes.m13288.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span6970 : doubleK4RevModes.m6970.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span2596 : doubleK4RevModes.m2596.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span1138 : doubleK4RevModes.m1138.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span183982 : doubleK4RevModes.m183982.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span65884 : doubleK4RevModes.m65884.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span61510 : doubleK4RevModes.m61510.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span22144 : doubleK4RevModes.m22144.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span9022 : doubleK4RevModes.m9022.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.doubleK4RevRows4
