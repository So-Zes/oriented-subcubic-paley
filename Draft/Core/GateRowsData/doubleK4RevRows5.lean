module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4Rev elementary gate -/

namespace Seven.GateBits.doubleK4RevRows5

def input0 : Chunk := ⟨0,
      wordBlock 24 60 0xa54035ab0b63ab1159ab32acab6b59ac3da5b33481b33485b3414bb80b63b82b59b835acb86b59c08da5c0c7acc0d791c5c1acc5d883c5d995c9a1a5c9d244c9d246cc0da2cc1daccc52f2ccc435d0a035d446f2d458f20558330a322e10b5a510d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec5a1a5cc52d6 ++
      wordBlock 24 4 0x98e90398eb03a10b63a14635⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4RevModes.m60052.check models[12]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 60 0x97691a98d913a1474ea16b4cab3366ab408eac3561ac3da2b334a9b33561b80b4cb845a8b86b4cb94435c0aba3c0bda2c0c629c59d94c5c0a9c5d993c9a266c9d274c9d394cc0da2cc2366cc3da2cc44f5cc4548cc454cd0c02bd0c435d446ced456d10558700a32a810e518298b9429c08d2ec4702ee5183506664e0c8d4e0cca5307615311135998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13ab1113b83561c5d870 ++
      wordBlock 24 3 0x808d95972366975913⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4RevModes.m60052.check models[12]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 37 0x93211eb718abb7468ed9aa63d9c475d9c595210b633286ce4206ce458d95782b63ac3da2d456d100bda2016b4c0256d1250d4c25402b258d95258da226c0ce4991954a101e4b0b4c4b0b636c1d956e221e9087a290a01e90a0359286ce9286d1932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4RevModes.m2704.check models[12]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 57 0x972759976903982b59a9b3acaa322eab0b63ab6b59b82b63b83bacb84bacb8982bb8c435c0cdacc246f2c5d872c5dd95c6c0cec6d902cc0da5cc1daccc43accc5595cc5cf2cca21eccc435ce221ece4435053c440558330a322e0a52d60a6a8110b5a510d70210e41d29ea4429ea8135462e35694b4e1c1d535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da1462eab414bc0aa33c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4RevModes.m65722.check models[12]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 53 0x98d91399aa7499b4a99aaa74a346a9ab6b4cb82b63b86b4cb9182bb94435b9b4a9c1aa74c256d1c42163c54035c5d993c6d913cc3da2cc42cecc44f5ccc435ce4435cea2740558700a32a810e51829c08d2e8cca2ec4702ee5183506664e0c8d530761531113598b945998a859d87072911372a06672e5187468ca868cca86a066970761972318988b13988b94ab1113ab32a8ab408dc5a066c5c08dcc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4RevModes.m65722.check models[12]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 55 0xab32acab4b4cb840ceb846f2b84bacb8982bb8c435b9182bc0c632c0cbacc0d903c246f2c256f2c421a5c54035c5a9a2c5cdacc5d873c6c0cecc2da2cc58f2cc5cf2cca21e053c440558330a322e0a52d60a6a8110b5a510d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4RevModes.m26356.check models[12]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 55 0xa09d95a0bda2a246a9a246caa346a9ab434cab4b4cb81ad1b8991ab94435c0aa34c0cc35c0dd95c12b61c12b63c1aa74c246cec5c6a9c5d993c6d913cc434ccc44f5cc4d4ccc5595cc5d95ccc435ccd310cea274ced2740558700a32a810e51829c08d2e8cca2ec4703506664e0c8d531113598b945998a872911372a06672e5187468ca868cca86a0669707619723189732a8988b13ab1113ab32a8b83561c5c08dcc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4RevModes.m26356.check models[12]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 37 0x626c8ca13662c0db110a60ce2ec2ce59859559d5957416d17462ce7466ce970963973963a11a2bab3163ab4b4cb81ad1b839a2b83b63b84b4cc0ada2c0cc35c0dc35c5d195c5dd95cc434ccc4d4ccc5595cc5d95056d4c0a5ad110b7a229819535482b4e121e5301638680ce98a435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4RevModes.m13234.check models[12]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 56 0x97235e9727599732ac982b59988b9198b9a299b48199b5a5a23c85a5414ba9b3acab4b4bab4b4cac33acb84bacb8c435c0cbacc12b59c256f2c5d872c5d883c6d8f2ce4435ced2d6d0a033d446f2d458f2053c440558330a322e0a52d60a6a8110b5a510e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702622a33626a817290d674694b86bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0d702c5a1a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4RevModes.m6916.check models[12]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 53 0x97271a99b4a9a246a9a346a9a9c08daa102bab4b4cb344a8b83b63b84b4cb8991ab8c435b9c4a9c0cc35c12a74c246cec256d1c5402bc5ada2c6c0cec6d913cc434ccc44f5cc5d95ce221ecea274d0a035d446ced456d10558700a32a810e51829c08d2e8cca2ec4703506664e0c8d531113598b945998a872911372a0667468ca868cca86a0669723189732a8988b13ab1113b83561c5a066c5c08dcc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4RevModes.m6916.check models[12]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 59 0x8721639707629732ac982b5998aa1998ab1999b48199b5a5a23c85a246f2a9b3acaa40ceab32acac3da2b844d1b84559b8c435c0d711c0d791c12b59c256f2c55833c5d9a2c6d8f2cc234cccc435ce221eced2d6d0c033d446f2d456d1053c440558330a322e0a6a8110b5a510d70210e41d29ea4435462e35694b4e1c1d4e52d6535681535702622a33626a817290d674694b86bd0298aa33a11c1da13c44a1462eab414bb835a5c0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4RevModes.m2542.check models[12]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 60 0x9722a897334c97336699b4a99aaa74a9b260aa4035ab115eac3da2b346a9b844cdb845a8b8991ab8c435b9182bb9c4a9c0c71ac0d7a2c12a74c1c6a9c256d1c5d888c6d870c6d913cc235ecc534cce4435ce44a9cea318ced274d0c02bd453940558700a32a810e518298b9429c08d2ec4702ee5183506664e0c8d531113598b945998a872911372a06672e5187468ca868cca86a0669723189732a8988b13ab1113ab408db83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4RevModes.m2542.check models[12]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 55 0x786b4c973363982b5999b48199b5a59a8ad1a246f2a9b3acab1159b818d6b8982bb94435c0d791c12a33c256d1c5c1acc5d883c6d8f2c9a1a5ce4435ce52d6ced244d0c033d0c035d456d1d456f205583305694b0a322e10b5a510d70210e41d29ea4435462e4e1c1d4e52d6535681535702621c1d626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4RevModes.m1084.check models[12]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 59 0x97068e99aa749aaa74a9c08dab3366ac1d95ac3561ac3da2b33561b344a9b819abb844f5b89913b8c435b9182bc0aba3c0c629c12a74c1aa74c5402bc5d993c6d870c6d913c9a266cc2366ce44a9ced274d453940558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506663507614e0c8d4e0cca5311135998a859d87072911372a06672e5187468ca868cca86a0669707619732a8988b13988b94ab1113ab32a8ab408db83561c5c08dcc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4RevModes.m1084.check models[12]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 49 0x2a0ad12a402b2b0b632c0d4c2c0d953407a23446ce4c0d4c4c1d955087a250901e5286ce52d6d1580ad1580b6358982b609d95612b63616b4c70902b70919570a01e70a035732163850d4c852035858d9585bda29406d19407a2980ad1980b63982b63a09d95a0bda2a246cea99195aa101eaa102baa4035aa40cec12b63c246cec256d1c52035c52163c5402bc54035c6c0ce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4RevModes.m6754.check models[12]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 39 0x2ac0ce519195702163872163a840cec440ce290b63296b4c2d8da23686ce36c6ce4d8d954d9d955206ce5256d15b0b4c601d95602b63606b4c72101e72102b722035848d9584bda29686d19b0b639b2b63a01d95a03da2a046cea9102ba9402ba94035c02b63c046cec056d1c4a01ec4a035c4c035⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4RevModes.m65668.check models[12]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 33 0x2ac0ce519195872163a840cec440ce290b63296b4c2d8da23686ce3686d136c6ce4d8d954d8da24d9d955206ce5256d15b0b4c601d95602b63606b4c72101e722035848d9584a0359b0b639b2b63a01d95a03da2a046cea9101ec02b63c046cec4c02b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4RevModes.m2488.check models[12]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 37 0xc4d195cdc47551919587216304bda2096b4c1256d1290b63294035296b4c2d8da23686ce36c6ce4d8d954d8da25206ce52101e5b0b4c5b0b63601d95602b6372101e72102b72201e848d9584a0359686ce9686d19b2b63a01d95a046cea94035c02b63c046cec056d1c4a01ec4c035⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4RevModes.m6700.check models[12]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 39 0x26c0754b10ab4b111e6ea31e92d6d193071193211eb718abb7192bd9aa63d9c475d9c4b5210b636a2035786b4ca5101eac3da2d0c02b00bda2016b4c0256d1250d4c25402b254035258d95258da226c0ce4a0ad14a101e4a102b4b0b636c1d956e221e9087a290a035932163b446ceb5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4RevModes.m59548.check models[12]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 36 0x26c0754b111e6ea25e6ea31e93071193211eb718abd9c475210b634206ce6a2035786b4ca5402bac3da2d456d100bda2016b4c0256d1250d4c258d95258da226c0ce4a0ad14a101e4b0b4c4b0b636c1d956e221e9087a290a0359286ce932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4RevModes.m20182.check models[12]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 42 0x26c0754b0b114b10ab4b111e6ea25e6ea31e6ee2ce92a0f593211eb439a2b5382bb718abb7192bd854d1d9aa63d9c475d9c4b5210b634206ce458da2786b4c8b2b63a5101ed0c02b00bda2016b4c0256d1250d4c25402b254035258d9526c0ce4a0ad14a101e4a102b6e221e9087a290a0359286ce932163b5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4RevModes.m7060.check models[12]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 60 0x782b63786b5997231e9732ac988b1199b485a16b59ab32aeab4133ab6b59ac1dacb80b63b82b59b86b4cb86b59b8b5a5c0aba3c256f2c5c08bc5d872cc0d95cc1d95cc3daccc5344d0a01ed446ced446f2d456d1053c4405583305694b0a322e0a6a8110b5a510d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535702621c1d622a337290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec0d702cc52d6 ++
      wordBlock 24 2 0x7446f27458f2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4RevModes.m59386.check models[12]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 55 0x7446ce7718a877191377691a782b63786b4c98b42998b5a898e91a99aa7499b4a9ab3366ac3561ac3da2b334a9b8458db86b4cc0c70ac256d1c5c1abc5d993cc235ecc3da2cc44cdce44a8d0a01ed456d10558700a32a810e51829c08d2e8cca2ec4702ee5183506664e0c8d530761531113598b945998a859d87072911372a066868cca86a066970761988b13988b94ab1113ab32a8ab408dc5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4RevModes.m59386.check models[12]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 59 0x97071698ab1998ab3398b3ac98b501a13c65a246f2a9b3acab32acab40b5b3414bb81195b833acb8982bc0ab19c256f2c5c0b5c5d872c5d873c6c0cec6d8f2c9a1a5c9d244cc2163cc21a5cc414bcc5344cc58f2ced244d456d1053c4405583305694b0a322e0a6a8110d70210e41d29ea4435694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da1462eb835a5c0aa33c0c62ec0d702c5a1a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4RevModes.m20020.check models[12]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 54 0x970d4c98aba398b42999b4a899b4a9ac1d95ac3da2b344a9b840ceb844f5b84548b845a8b8c435c0a21ec0aba3c5c1abc5d993c6d913cc235ecc44cdcc52f0ce221ed446ced456d10558700a32a810e518298b9429c08d2ec4703506664e0c8d530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13988b94ab1113ab32a8ab408db83561c5a066c5d870⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4RevModes.m20020.check models[12]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 57 0x9739639889a2988a23988b11988b9198ab1999b485ab32acab4173ac33acb81bacb834c1b83963b83b63b83bacb84b4cb84bacc12b59c256f2c5a19dc5ada2c5d872c9d246cc2cf2cc4daccc5595cc5d95d0a01ed446ced456d1d458f20558330a322e0a6a8110b5a510e41d29ea4435462e35694b4e1c1d4e52d6535681535702621c1d622a337290d674694b86bd0298b5a5a11c1da13c44a1462eab414bc0aa33c0c62ec0d702c5a1a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4RevModes.m6898.check models[12]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 56 0x988ba398b82b99aa7499b4a9ab4b4cac1d95ac3da2b819abb839a2b83b63b844f5b845a8b8982bb89910b8c435b9c48dc0cc35c256d1c5ada2c5d195c5d993c6d910cc2374cc44f5cc4d4ccc54d1d446ced45394d456d110e51829c08d2ec4703506664e0c8d4e0cca531113598b945998a859d87072911372a06672e5187468ca86a0669707619723189732a8988b13988b94ab1113ab32a8ab408db83561c5a066c5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4RevModes.m6898.check models[12]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 36 0x26c0754b111e6ea25e6ea31e92a07593071193211eb718abb7468ed844f5d9aa63d9c475d9c4b54206ce6a2035a54035d0c02b00bda20256d1250d4c25402b254035258d95258da226c0ce4991954a0ad14a101e4b0b4c4b0b636e221e9087a29286ce932163b5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4RevModes.m580.check models[12]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0x535716626a8c7458f297231e973344988b11a13c65a16b59ab115eab3344ab4173ab6b4cac3dacb3414bb82b59b834c1c0ab19c0d791c5a0b5c5bdacc5c1abc5d872c5d873c9a1a5c9d246cc0d95cc0da2cc1dacd446f2053c440558330a322e0a6a8110d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ecc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4RevModes.m59332.check models[12]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 60 0x76221e97236697691a98b429a16b4ca346a9ab3366ab414eac3561ac3da2b834e1b844f5b9182bc0aba3c0c70ac0c78ac0c7a9c58d94c5bda2c5d993c9d270cc235ecc44cdcc4548cc45a9cc5374d0a01ed0c435d446ced45394d456d10558700a32a810e518298b9429c08d2ec4702ee5183506663507614e0c8d4e0cca5311135998a859d87072911372a06672e518868cca86a0669707619723189732a8988b13988b94ab32a8ab408dc5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4RevModes.m59332.check models[12]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4RevModes.m60052,[input0]⟩,⟨doubleK4RevModes.m60052,[input1]⟩,⟨doubleK4RevModes.m2704,[input2]⟩,⟨doubleK4RevModes.m65722,[input3]⟩,⟨doubleK4RevModes.m65722,[input4]⟩,⟨doubleK4RevModes.m26356,[input5]⟩,⟨doubleK4RevModes.m26356,[input6]⟩,⟨doubleK4RevModes.m13234,[input7]⟩,⟨doubleK4RevModes.m6916,[input8]⟩,⟨doubleK4RevModes.m6916,[input9]⟩,⟨doubleK4RevModes.m2542,[input10]⟩,⟨doubleK4RevModes.m2542,[input11]⟩,⟨doubleK4RevModes.m1084,[input12]⟩,⟨doubleK4RevModes.m1084,[input13]⟩,⟨doubleK4RevModes.m6754,[input14]⟩,⟨doubleK4RevModes.m65668,[input15]⟩,⟨doubleK4RevModes.m2488,[input16]⟩,⟨doubleK4RevModes.m6700,[input17]⟩,⟨doubleK4RevModes.m59548,[input18]⟩,⟨doubleK4RevModes.m20182,[input19]⟩,⟨doubleK4RevModes.m7060,[input20]⟩,⟨doubleK4RevModes.m59386,[input21]⟩,⟨doubleK4RevModes.m59386,[input22]⟩,⟨doubleK4RevModes.m20020,[input23]⟩,⟨doubleK4RevModes.m20020,[input24]⟩,⟨doubleK4RevModes.m6898,[input25]⟩,⟨doubleK4RevModes.m6898,[input26]⟩,⟨doubleK4RevModes.m580,[input27]⟩,⟨doubleK4RevModes.m59332,[input28]⟩,⟨doubleK4RevModes.m59332,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[12]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span60052 : doubleK4RevModes.m60052.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span2704 : doubleK4RevModes.m2704.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span65722 : doubleK4RevModes.m65722.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span26356 : doubleK4RevModes.m26356.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span13234 : doubleK4RevModes.m13234.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span6916 : doubleK4RevModes.m6916.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span2542 : doubleK4RevModes.m2542.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span1084 : doubleK4RevModes.m1084.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span6754 : doubleK4RevModes.m6754.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span65668 : doubleK4RevModes.m65668.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span2488 : doubleK4RevModes.m2488.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span6700 : doubleK4RevModes.m6700.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span59548 : doubleK4RevModes.m59548.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span20182 : doubleK4RevModes.m20182.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span7060 : doubleK4RevModes.m7060.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span59386 : doubleK4RevModes.m59386.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span20020 : doubleK4RevModes.m20020.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span6898 : doubleK4RevModes.m6898.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span580 : doubleK4RevModes.m580.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span59332 : doubleK4RevModes.m59332.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.doubleK4RevRows5
