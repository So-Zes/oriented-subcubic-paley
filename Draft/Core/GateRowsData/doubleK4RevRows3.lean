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
public import Draft.Core.GateRowsData.doubleK4RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4Rev elementary gate -/

namespace Seven.GateBits.doubleK4RevRows3

def input0 : Chunk := ⟨1,
      wordBlock 24 60 0xa9c08dab3328ac3da2b33561b8199ab89918b8991ab8c435b998a8b9c48dc0ab18c0d795c12a74c256d1c42163c5d8b0c6d870c9a266cc44e9cc5374ce44a9cea318ced274d0c035d45394d456d10558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506663507614e0c8d4e0cca531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13988b94ab1113ab32a8ab408db83561c5a066c5d870cc5394 ++
      wordBlock 24 2 0x99b4a89aaa74⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4RevModes.m1090.check models[12]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 55 0x4e14d1621ad198a9a2a14d4cc0a7a2043da2086b4c1056d13487a24d0d4c7191959a0ad1aac0cec721630b6b4c2a0ad12a40352b0b4c2b0b632b6b4c2c0d952c0da22e44353406d13446ce4c0d954c0da25087a250902b5286d1580b4c580b6358982b609d95612b6370902b70a01e73216375182b850d4c85201e858d95858da285bda29406ce9406d195221e980b4ca09d95a246cea99195b8c435c12b63c246cec5201e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4RevModes.m6760.check models[12]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 40 0x96d6d1a9434cbb6b4cc4a9a2cdbda2096b4c290b4c290b63296b4c2d8d952d8da23686d136c6ce4d8da24d9d955206ce52102b5256d15b0b4c5b0b63601d95602b63606b4c72101e72201e848da284a03584bda29686d19b0b4c9b2b63a01d95a03da2a046cea9101ea9402bc02b63c046cec056d1c4c02b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4RevModes.m65674.check models[12]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 38 0xcdd246cdd27429634c5254d17214d184b9a2a9434c5187a25a182b76182b76221e94a21eb9182bb94435cca21eccc435290b63296b4c36c6ce4d8da24d9d955206ce606b4c72102b72201e848d95848da284bda29686d19b0b4ca01d95a03da2a94035c02b63c046cec056d1c4a035c4c035⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4RevModes.m26308.check models[12]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 25 0xa9434cc4a9a2cdada2056d4c10b7a236c6ce4d8d954d8da24e121e5256d172201e8680ce9686d19b0b4c9b2b63a01d95a9402bc046cec4c035290163606d4c722435a037a2c05ad1c4c82b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4RevModes.m13186.check models[12]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 40 0xbb3485bb44a9cdd246cdd274a016d1c04d4c2d0d4c2d44355a182b9487a294a21e04bda2096b4c1256d1290b4c290b632940352d8d953686d136c6ce4d8da24d9d955206ce52102b5b0b4c5b0b63602b63606b4c72102b72201e848d95848da284bda29686ce9b0b4c9b2b63a046cea9402bc056d1c4a01e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4RevModes.m6868.check models[12]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 37 0xbb3485bb44a9cdd246cdd2742de5952ac0ce5191959487a204bda2096b4c1256d12940353686d14d8d954d8da252102b5256d15b0b63601d95606b4c72101e72203584a03584bda29686ce9686d19b0b4c9b2b63a03da2a046cea9101ea9102ba9402bc02b63c056d1c4c02bc4c035⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4RevModes.m2494.check models[12]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 42 0x76e91abb3481bb44a9c056f2c4d902c4d910cdd244cdd274cda3a22a8ad12d0d4c2d44354f0d4c5187a25a0ad176221e870d4c9487a29a8ad1b94435ccc4351256d1294035296b4c36c6ce4d8da24d9d9552102b602b63606b4c72201e848d9584bda29686d19b0b4c9b2b63a01d95a03da2a94035c046cec056d1c4a01e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4RevModes.m1036.check models[12]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 41 0xbb3485bb44a9cdd246cdd274a016d1c04b4cc04d4c2a8ad1870d4cb94435ccc43504bda2096b4c1256d1290b4c2940352d8d952d8da23686d136c6ce4d8d954d8da24d9d955206ce5206d15b0b63601d95602b63606b4c72101e72102b72201e848da284bda29686ce9b0b4ca01d95a9101ec046cec056d1c4a01e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4RevModes.m6706.check models[12]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 21 0x25416b258c9525c1b5268d2226c04e498a4c4a10de4b0b234b10954b116b6e1c956ea2de90a1b592864e92a0de930691932123b5464eb7196bd8ab23d9c5b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4RevModes.m20188.check models[12]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 32 0x3507514e0ce2970751988b8ca11c15a1460ec0aa23298a9129ea4c2e8c4c2e8d2235464e4e1c95530722598a4c598a91621c9572a0de72a12374196b7422de868c4c97069197072298ab23ab1095ab416bb8196bb845b5c5c1b5cc22decc45b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4RevModes.m20026.check models[12]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 32 0x621c15622a23a11c15a1460ec0aa23c0c60e298a9129c1b52e8c4c35464e4e1c9553072253116b598a4c598a91621c957290de74196b7422de868c4c86a12397069197072298ab23a1464eab416bb8196bb845b5c0ab23c5a1b5cc22decc45b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4RevModes.m59338.check models[12]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 31 0x3507514e0ce2988b8ca11c15c0c60e298a9129c1b529ea4c2e8c4c2e8d2235464e4e1c9553072253116b598a91621c9574196b868c4c86a0de97069197072298ab23a1464eab416bb8196bb845b5c0ab23c5c04ec5c1b5cc22decc45b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4RevModes.m19972.check models[12]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 35 0x72912b988b8ca11c15ab412bc0c60ec5a0b5298a9129c1b529ea4c2e8c4c2e8d2235064e4e1c9553072253116b598a4c598a91621c957290de72a12374196b7422de868c4c86a0de86bd22970722988b23a1464eab1095ab416bb845b5c0ab23c5a1b5cc22decc45b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4RevModes.m6850.check models[12]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 19 0xbd22016a4c02569125c1b5268d2226c04e4a10de4b116b6e1c956e22de6ea2de92864e92a123930691932123b5196bb5464ed8ab23d9c5b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4RevModes.m532.check models[12]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 38 0x6ea31eb546ceb718abb73963d8d595d9c475d9d595210b6332c6ce4206ce4591956a2035782b63786b4c808d95a5101eac3da2d0a035d0c02bd456d100bda2016b4c0256d1250d4c25402b258d9526c0ce4991954a0ad14a101e4b0b636c1d956e221e9087a290a01e932163b5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4RevModes.m184198.check models[12]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 39 0xb718abd9c475210b6332c6ce4206ce458d95459d956a102b6a2035786b4c808d958b2b63a5101ea54035ac3da2d0a035d0c02bd456d100bda2016b4c0256d125402b258d95258da226c0ce4991954a0ad14a101e4b0b636c1d956e221e90a0359286ce9286d1932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4RevModes.m66100.check models[12]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 35 0x26c0754b111e93211eb432ceb718abb7474ed85963d9aba3d9c475d9d9a2210b63786b4ca5101eac3da2d456d100bda2016b4c0256d125402b258d95258da226c0ce4991954a0ad14a101e4b0b636c1d956e221e9087a290a0359286ce932163b446ced82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4RevModes.m61726.check models[12]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 38 0x6ea31eb718abd840ced85963d9c475d9d9a23286ce32c6ce4206ce459d95786b4c8b0b638b21638b2b63ac1d95ac3da2d456d100bda2016b4c0256d1250d4c25402b254035258d954991954a0ad14a101e4b0b636c1d956e221e90a01e90a0359286ce9286d1932163b446ced82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4RevModes.m22360.check models[12]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 36 0x6ea31eb718abd85963d9c475d9d595210b6332c6ce4206ce459d956a2035786b4c808d958b2b63a5101eac3da2d456d100bda2016b4c0256d125402b258da226c0ce4a0ad14a101e4b0b4c4b0b636c1d956e221e9087a290a0359286ce932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4RevModes.m9238.check models[12]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 38 0x6c0d956c654c93211e933563b406ceb433a2b718abb73363d858d1d9c475d9d995210b633286ceac3da200bda2016b4c0256d1250d4c258d95258da226c0ce4991954a0ad14a102b4b0b4c4b0b636c1d956e221e9087a290a01e90a0359286ce9286d1932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4RevModes.m60268.check models[12]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 40 0x782b6397231e97235e972963973963988b11988b91988ba398a9a298b82ba246ceab111eab4b4cac1d95ac3da2b81595b81ad1b83963b839a2b83b63b844f5b84b4cc0ca2bc0cc35c0d711c246cec256d1c5a075c5ada2c5c075c5dd95c6c0cecc42cecc54d1cc5d95d0a01ed0c02bd0c435d446ced456d1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4RevModes.m6889.check models[12]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 57 0x9885a5988b9198bb0399b48199b48599b5a5a14672ac3dacb84b4cb84bacb8982bb8c435c246f2c5ada2c5d902c5dc44c5dc85c6d902c6d903cc2cf2cc2da2cc5595ced244d0a1a5d0c033d458f2053c440558330a322e0a52d60a6a8110d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec0d702⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4RevModes.m184036.check models[12]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 53 0x99aa7499b46099b4a9aa102bab4b4cac1d95b346a9b839a2b844f5b845a8b8991ab8c435c0d711c0dc35c12b63c246cec54035c5a9a2c5d993c6d913cc434cce221eced274d0c435d446ce0558700a32a810e51829c08d2e8cca2ec4703506664e0c8d530761531113598b945998a872911372a06672e5187468ca868cca86a066970761972318988b13988b94ab32a8ab408db83561c5a066c5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4RevModes.m184036.check models[12]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 57 0x7446f2972759975903988b9198ab1999b485ab6b59ac3dacb80b63b82b63b83bacb84bacb86b59c0aa19c58da5c5cdaccc1daccc3daccc5cf2ce221ece4435d0c435d446f2053c4405583305694b0a322e0a52d60a6a8110b5a510d70210e41d29ea4435462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eb835a5c0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4RevModes.m65938.check models[12]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 54 0x77191a77231897236699aa7499b4a9a9b2a8ab6b4cac1d95ac3da2b82b63b845a8b84b4cb8991ab8c435b9b4a8b9b4a9c5d993c6a066c6d913cc2366ce221ed0a035d446ced456d10558700a32a810e518298b9429c08d2e8cca2ec4703506664e0c8d531113598b945998a859d87072911372a06672e5187468ca868cca86a0669723189732a8988b13ab1113ab32a8ab408db83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4RevModes.m65938.check models[12]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 58 0x786b59988b9198a21e98b9a299b48199b485a5414ba9b3acac33acac3dacb3414bb833acb83963b84bacb8982bc0c632c5ada5c5d883c9d246cc58f2cc5cf2ce4435d446f2d452d6d456d6053c4405583305694b0a322e0a52d60a6a8110d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298b5a5a11c1da13c44a1462eab414bc0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4RevModes.m26572.check models[12]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 54 0x97396398a21e99b46099b4a9ab434cab46a9ab4b4cac1d95b3408db344a8b344a9b346a9b81ad1b839a2b844f5b8991ab9c4a8c0ca2bc0cc35c0dd95c12b63c256d1c5c6a9c5cc8dc5d993c6d913c9aa74cc2b63ced310d0c435d456d10558700a32a810e518298b9429c08d2ec4703506664e0c8d531113598b945998a872911372a0667468ca868cca86a066970761988b13ab1113b83561c5a066c5c08dcc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4RevModes.m26572.check models[12]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 40 0x539630a62ce10d5952ee2ce59d5956266ce72e0ce7462ce9729639739639889a2a1161ea13a2ba13b63ab3163ab3b63ab434cab4b4cb81595b81ad1b83963c0a61ec0ada2c0cc35c0dd95c5a9a2c5ada2c5d195cc2da2cc42cecc5595056d4c0a5ad110b7a229819535482b4e121e5301638680ce98a435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4RevModes.m13450.check models[12]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 57 0x7446f2782b5997234c9732ac9732ae97690398aa1998d83398e41dab6b4cac1dacb80b4cb844d1c0aa19c256f2c5c08bc5c195c5d9a2cc0da5cc234ccc3daccc44d1d0a033d0c033d446f205583305694b0a322e0a52d60a6a8110b5a510e41d29ea4429ea8135462e35694b4e52d6535681621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4RevModes.m61564.check models[12]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4RevModes.m1090,[input0]⟩,⟨doubleK4RevModes.m6760,[input1]⟩,⟨doubleK4RevModes.m65674,[input2]⟩,⟨doubleK4RevModes.m26308,[input3]⟩,⟨doubleK4RevModes.m13186,[input4]⟩,⟨doubleK4RevModes.m6868,[input5]⟩,⟨doubleK4RevModes.m2494,[input6]⟩,⟨doubleK4RevModes.m1036,[input7]⟩,⟨doubleK4RevModes.m6706,[input8]⟩,⟨doubleK4RevModes.m20188,[input9]⟩,⟨doubleK4RevModes.m20026,[input10]⟩,⟨doubleK4RevModes.m59338,[input11]⟩,⟨doubleK4RevModes.m19972,[input12]⟩,⟨doubleK4RevModes.m6850,[input13]⟩,⟨doubleK4RevModes.m532,[input14]⟩,⟨doubleK4RevModes.m184198,[input15]⟩,⟨doubleK4RevModes.m66100,[input16]⟩,⟨doubleK4RevModes.m61726,[input17]⟩,⟨doubleK4RevModes.m22360,[input18]⟩,⟨doubleK4RevModes.m9238,[input19]⟩,⟨doubleK4RevModes.m60268,[input20]⟩,⟨doubleK4RevModes.m6889,[input21]⟩,⟨doubleK4RevModes.m184036,[input22]⟩,⟨doubleK4RevModes.m184036,[input23]⟩,⟨doubleK4RevModes.m65938,[input24]⟩,⟨doubleK4RevModes.m65938,[input25]⟩,⟨doubleK4RevModes.m26572,[input26]⟩,⟨doubleK4RevModes.m26572,[input27]⟩,⟨doubleK4RevModes.m13450,[input28]⟩,⟨doubleK4RevModes.m61564,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[12]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span1090 : doubleK4RevModes.m1090.Span models[12]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span6760 : doubleK4RevModes.m6760.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span65674 : doubleK4RevModes.m65674.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span26308 : doubleK4RevModes.m26308.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span13186 : doubleK4RevModes.m13186.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span6868 : doubleK4RevModes.m6868.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span2494 : doubleK4RevModes.m2494.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span1036 : doubleK4RevModes.m1036.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span6706 : doubleK4RevModes.m6706.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span20188 : doubleK4RevModes.m20188.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span20026 : doubleK4RevModes.m20026.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span59338 : doubleK4RevModes.m59338.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span19972 : doubleK4RevModes.m19972.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span6850 : doubleK4RevModes.m6850.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span532 : doubleK4RevModes.m532.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span184198 : doubleK4RevModes.m184198.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span66100 : doubleK4RevModes.m66100.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span61726 : doubleK4RevModes.m61726.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span22360 : doubleK4RevModes.m22360.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span9238 : doubleK4RevModes.m9238.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span60268 : doubleK4RevModes.m60268.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span6889 : doubleK4RevModes.m6889.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span184036 : doubleK4RevModes.m184036.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span65938 : doubleK4RevModes.m65938.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span26572 : doubleK4RevModes.m26572.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span13450 : doubleK4RevModes.m13450.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span61564 : doubleK4RevModes.m61564.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.doubleK4RevRows3
