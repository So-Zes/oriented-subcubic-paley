module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4Rev elementary gate -/

namespace Seven.GateBits.doubleK4RevRows2

def input0 : Chunk := ⟨0,
      wordBlock 24 58 0x8b2b638ebd0298ab33a16b59ab0b4cab1b59ab3b63ab4173ac33acb80b63b83bacb94435c0cbacc0cdacc0d616c5a19dc5bdacc5c0b5c5cdacc9a1a5cc0d95cc1daccc5595cca21ed0c02ed446f2d456f2053c440558330a322e0a52d60a6a8110d70210e41d29ea4435462e35694b4e1c1d4e52d6535681621c1d622a33626a817290d674694b86bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4RevModes.m65890.check models[12]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 60 0x98a9a2a14c74a16b4cab0b4cab6b4cac3da2b334a9b33561b346a9b834e9b86b4cb9182bc08da2c0a71ac0ada2c0c70ac1aa74c1c6a9c5c18dc5d195cc2374cc3da2cc44e9cc5374d0c02bd0c435d446ced456d10558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506664e0c8d4e0cca530761531113598b945998a859d87072911372a06672e5187468ca868cca86a066970761972318988b13ab1113ab32a8b83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4RevModes.m65890.check models[12]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 58 0x94b3ac97216397334498b3aca13b63a14435a14b4ca54035ab1b59ab4173b3414bb81bacb84bacb9182bb94435c0cbacc0dd02c1d681c5a19dc5cdacc5d982c5dd95c9a1a5cc2cf2cc43accc58f2cc5cf2d458f2053c4405583305694b0a322e0a52d60a6a8110b5a510d70210e41d29ea4435462e35694b4e1c1d4e52d6535681621c1d622a33626a817290d686bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bc0c62ec5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4RevModes.m26524.check models[12]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 54 0x86a91a9aaa74a1182ba14c35a14d4ca5402bab4b4cb33561b346a9b8199ab81ad1b844e9c0ada2c0c70ac0d310c1aa74c5dc74cc2163cc2374cc4d4cd0a01ed0c435d456d10558700a32a810e518298b9429c08d2e8cca2ec4703506664e0c8d530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669723189732a8988b13988b94ab1113ab32a8b83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4RevModes.m26524.check models[12]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 43 0x621ad162261e7294d17296d17416d17427a274634c7466ce97034c9885959889a298b9a298ba2ba11a2ba13a2ba14b4ca14c35a14d4cab3163ab3b63ab434cab4b4cb81595b83b63b84b4cc0ac35c0ada2c0cc35c5a9a2c5ada2c5d195cc42cecc434ccc5595cc5d95056d4c0a5ad110b7a235482b4e121e5301638680ce98a435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4RevModes.m13402.check models[12]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 55 0x74696386a0ce98d83398e41da16b59ab0b4cab0b63ab112bab40b5ac3dacb3414bb80b63c08d95c0aa23c0ab33c0c60ec0c732c0d616c58d95c5a05ec5bdacc9a1a5c9d246cc0d95d0c435d446ced458f2053c4405583305694b0a322e0a52d60a6a8110b5a510d70210e41d35462e35694b4e1c1d4e52d6535681621c1d622a33626a817290d674694b86bc4498aa3398b5a5a11c1da13c44a1462eab414bb835a5c5a1a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4RevModes.m61516.check models[12]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 60 0x9ab460a12b63a1460ea16b4cab6b4cac3da2b33561b346a9b83595b844d1b844e9b84595b94470c0c61ec0c70ac0d7a2c5bda2c9d274cc0da2cc234ccc2374cc44e9cc5374d0a035d0c02bd45394d456d10558700a32a810e518298b9429c08d2ec4702ee5183506663507614e0c8d530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13988b94ab1113ab32a8ab408dc5a066c5c08dc5d870cc5394 ++
      wordBlock 24 2 0x808da298d913⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4RevModes.m61516.check models[12]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 57 0x7469638ebc4494b3ac97216398aa2398b3aca1322ea13c25a13c6ca1460eab1163ab3344ab40b5b3414bb818f2b840ceb94435c0aa23c0c60ec5a0b5c5a19dc5c0b5c5d982c9a1a5cc22cecc414bcc4559cc58f2d458f2053c4405583305694b0a322e0a52d610b5a510d70210e41d29ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d686bc4498aa3398b5a5a13c44a1462eab414bb835a5c0d702cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4RevModes.m22150.check models[12]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 59 0x76221ea11c54a14435a1460ea1461ea346a9a5101ea5402bb346a9b8199ab83595b93460c0aa2bc0d71ac1aa74c5c0b5c5c4a9c5c6a9c5d850cc2163cc2b63cca21ecca318d0a035d0c02bd456d10558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506664e0c8d530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13988b94ab1113ab32a8ab408db83561c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4RevModes.m22150.check models[12]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 60 0x988bac98b82ba11c15a11c6ca14a33a5182bab1b59ab3b63ab40b5b33485b83bacb84595b84bacc0ac1dc0c732c0cc35c0d61ec0d732c0dd95c5a05ec5a0b5c5cdacc5d195c5dd95c9a1a5c9d246cc22cecc2cf2cc5cf2d0c02ed446f2d456d6d458f2053c440558330a322e0a6a8110b5a510e41d29ea8135462e35694b4e1c1d4e52d6535702621c1d622a33626a817290d674694b86bc4498aa3398b5a5a13c44a1462eab414bb835a5c0d702c5a1a5cc52d6 ++
      wordBlock 24 1 0x746963⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4RevModes.m9028.check models[12]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 60 0xab3b63b33561b346a9b83595b844e9b8458db9182bc0a71ac0aa2bc0ada2c0c61ec0c70ac0d61ec0d7a2c1c6a9c5a05ec5a0b5c5a870c5ac74c5ada2c5c0b5c5c18dc5cc74c5d8b0c9d274cc234ccc2da2cc434ccc44d1cc44e9cc54d1cc5d95d0a01ed0a035d0c035d446ced456d10558700a32a829c08d2e8cca2ec4702ee5183506664e0c8d531113598b945998a859d87072911372a06672e5187468ca868cca86a066972318988b13ab1113ab408dcc5394 ++
      wordBlock 24 6 0x98b82b98ba2b9ab460a11c54a11c74a14b4c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4RevModes.m9028.check models[12]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 57 0x7469598b2b598b2b6398d83398e41da16b59a5102eab1159ab3363ab40b5ab4173ac3dacb818d6b83563c08da5c0c7acc0d795c5a19dc5bdacc5c0b5c5c1acc9d244cc1daccc44cecc454bcc5344d446f2d458f20558330a322e0a6a8110b5a510e41d29ea4435462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4RevModes.m60058.check models[12]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 60 0x97691aa12a74a14635a16b4cab3328ab6b4cac3da2b344a9b82b63b94435c09d95c0bda2c0c70ac0d795c1c6a9c58d95c59d95c5a1a2c9d394cc0da2cc2374cc23a2cc44e9cc454cccd310d0a01ed0c02bd456d10558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506664e0c8d530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13988b94ab32a8b83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4RevModes.m60058.check models[12]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 54 0x74695986a05e8ebc4494b3ac97216398a03598b42b98b42e98b5aca11d59a1322eab40b5ab4173b3414bb810d6b818d6b81995b94435c0aa1ec0c7acc5a19dc5c1accc414bcc44cecc45accca21ed0c02ed456f20558330a322e0a52d610d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681621c1d626a817290d674694b86bc4486bd0298aa3398b5a5a13c44a1462eab414bc0aa33c0d702c5a1a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4RevModes.m20692.check models[12]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 60 0xa1474ca346a9a5182bac3da2b3448db344a9b818d1b8199ab844e9b8454cc0aa23c0ab18c0aba2c0c70ac0d394c0d710c0d795c5a1a2c5aa74c5c4a8c5c6a9c5d8b0c9a266c9d270cc2163cc23a2cc2b63cc458dcca21ed0a01ed0c02bd0c435d45394d456d10558700a32a810e518298b9429c08d2ec4703506663507614e0c8d4e0cca531113598b945998a859d87072911372a06672e51886a0669723189732a8988b13988b94ab1113ab408db83561c5d870 ++
      wordBlock 24 6 0x786b4c9734a998b528a13c2ba14635a14674⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4RevModes.m20692.check models[12]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 60 0xab4173ab4b4cb3414bb81bacb83541b83963b83bacb845acb84bacc0c635c0c732c0c7acc0cbacc0cdacc0d795c0dd02c5a05ec5a0b5c5cdacc5dc44c5dc85c9a1a5c9d244cc22f2cc2cf2cc44cecc4daccc5cf2cca21ed0a033d0c035d446ced446f2d458f205583305694b0a322e0a52d60a6a8110d70210e41d29ea4435462e35694b4e1c1d4e52d6535681621c1d622a33626a817290d674694b86bc4486bd0298b5a5a13c44a1462eab414bc0aa33c5a1a5 ++
      wordBlock 24 9 0xa11a2ba14b4ba5182ba54033a54035ab1159ab1b59ab3b63ab40b5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4RevModes.m7570.check models[12]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 24 60 0xa5182bab3328b344a9b346a9b8199ab81b94b83b63b94435c0ad1ac0ca2bc0cc35c0d710c0d795c1c6a9c5a9a2c5ac74c5cc8dc5d8b0c5dc74c9d274cc2da2cc434ccc44e9cc458dcc4ccacc5374cc54d1d0a01ed0a035d0c435d45394d456d10558700a32a810e518298b942ec4702ee5183506663507614e0c8d5311135998a859d87072911372a06672e5187468ca868cca86a066972318988b13988b94ab1113ab32a8ab408db83561c5c08dc5d870cc5394 ++
      wordBlock 24 5 0x98ab18a14670a14c35a14c74a346a9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4RevModes.m7570.check models[12]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 43 0x4a1ad16e94d190a7a2b5382bb5434cb73963b7434cd854d1d8d435d9a9a2d9c4b5d9d595210b63216b4c3286d14206ce458da26a2035786b4ca5101eac3da2d0c035d446ce00bda2016b4c0256d1250d4c254035258d95258da24991954a0ad14a102b4b0b4c6c1d956e221e9087a290a01e9286ce9286d1b446ceb5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4RevModes.m7084.check models[12]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 43 0x9334859334a96ee4d1b419a2b5334cb5460eb5461eb7334cd8aa23d8aa2bd8d9a2d9c4b5d9c595d9d9a2210b63210d4c3286d14206ce4256d1459d95808d95808da28b0b4cac3da2d456d100bda2016b4c250d4c25402b258d95258da24a0ad14a101e4b0b4c4b0b636c1d956e221e9087a290a035932163b446ceb5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4RevModes.m2710.check models[12]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 51 0xd8d902d8d903d9d8704a10d16c654c90a1a2b433a2b54635d858d1d9d995216b4c3286d132c0ce32c6ce4206ce4256d1458da24591956a20356a221e786b4c8087a2808d958b0b4c8b2163a5182ba5402bac3da2d0c035d0c435d456d100bda2016b4c0256d1250d4c254035258da226c0ce4a0ad14a102b4b0b636c1d956e221e9087a290a0359286d1932163b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4RevModes.m1252.check models[12]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 56 0x95322e972963ab1b59ab3b63ab4173b81595b82b59b83bacb86b59b9182bc0cdacc0d616c246f2c42163c4414bc58da5c5bc44c5bdacc6d8f2cc0d95cc2da5cc43accc5595cc5cf2cca21eccc435053c4405583305694b0a322e0a52d60a6a8110d70210e41d29ea4435462e35694b4e1c1d4e52d6535681621c1d622a33626a817290d686bc4498aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4RevModes.m65728.check models[12]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 54 0x94a318a13a2baa40ceab6b4cb83b63b86b4cb89913b8991ab8c435b9182bb94435c0dd95c256d1c52163c54035c55870c58da2c5d195c6a066c6c0cecc1d95cc434ccc5374cca318ccc435ce221ece448dce44a9cea3180558700a32a810e51829c08d2e8cca2ec4702ee518350666350761530761531113598b945998a859d87072911372e5187468ca86a066970761972318988b13ab1113ab32a8ab408dc5a066⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4RevModes.m65728.check models[12]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 53 0xab1b59ab4173b84bacb8982bb8c435b9182bc246f2c42163c5414bc5a19dc5c0b5c5dc85c5dd95c6c0cecc4daccc5595cc58f2cca21eccc435ce221eced2d6053c4405583305694b0a322e0a52d60a6a8110b5a510d70210e41d29ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4498b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec0d702c5a1a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4RevModes.m26362.check models[12]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 52 0xa31d1aa346a9aa32a8ab434cb81ad1b8c435b9182bc0cc35c0d310c0dd95c1aa74c1c6a9c256d1c5402bc54035c5ac74c5c6a9c6c0cecc4d4cccc435cec470ced3100558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506664e0c8d530761531113598b945998a872911372a06672e5187468ca868cca86a0669723189732a8988b13ab1113ab32a8ab408db83561c5a066c5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4RevModes.m26362.check models[12]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 47 0x5989a262661e7294d17296d172e0ce72e6ce7416d17427a27429637462ce97034c97396398a9a2a13a2ba14a2ba14b4ca14c35a14d4cab3163ab3b63ab434cab4b4cb814d1b81ad1b83b63c0a7a2c0ac35c0ada2c0dc35c0dd95c5a9a2c5ada2c5d195cc2da2cc42cecc434ccc4d4ccc5d95056d4c0a5ad110b7a229819535482b4e121e5301638680ce98a435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4RevModes.m13240.check models[12]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 54 0x953246972963982b6399b485a23c85a246f2a5414ba99195ab112bab4173b83b63b84bacb8c435b9182bc15646c5c0b5c5dc85c6c0cecc2cf2cc43accc5d95ccc435ced2d6d456f20558330a322e0a6a8110d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d686bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4RevModes.m6922.check models[12]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 53 0x98a9a2a9c08dac3da2b346a9b89913b8c435b9182bb998a8b9c48dc0ca2bc0cc35c12b63c1aa74c256d1c6d913cc4d4ccc5374ce221ece44a9cea318ced274d0a035d456d10558700a32a810e518298b9429c08d2ec4702ee5183506664e0c8d4e0cca531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13ab1113ab32a8b83561c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4RevModes.m6922.check models[12]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 59 0x87216395322e980b63982b6398aa2399b5a5a246cea246f2a99195ab4173ac3dacb83595b84559b8982bc0d616c0d732c12b63c42163c5a0b5c5a19dc5c0b5c6c0cec9a1a5cc22cecc4559cc52cecc534cce221eced246d446f205583305694b0a322e0a52d610b5a510d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681622a33626a817290d674694b86bc4498aa3398b5a5a11c1da13c44a1462eab414bb835a5c0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4RevModes.m2548.check models[12]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 57 0x99aa7499b46099b4a99aaa749ab460aa32a8ab412bac3da2b346a9b83595b84595b89913b93460b9c48db9c4a9c0c70ac0c71ac12a74c1aa74c246cec5402bc6d870cc44e9ce221ecea266cec470d0a035d456d10558700a32a810e51829c08d2ec4702ee5183507614e0c8d4e0cca530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b94ab32a8ab408dc5a066c5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4RevModes.m2548.check models[12]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 57 0x94b3ac95322e973363982b5998b42e99b4819a8ad1a11d59a246f2a99195ab40b5ab412bac3dacb83563b8982bc5c0b5c5c1acc6c0cec9d244cc5395ccc435ce4435ce52d6d0c035d456f2d458f205583305694b0a322e0a52d610b5a510d70210e41d29ea8135462e35694b4e1c1d4e52d6535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4RevModes.m1090.check models[12]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4RevModes.m65890,[input0]⟩,⟨doubleK4RevModes.m65890,[input1]⟩,⟨doubleK4RevModes.m26524,[input2]⟩,⟨doubleK4RevModes.m26524,[input3]⟩,⟨doubleK4RevModes.m13402,[input4]⟩,⟨doubleK4RevModes.m61516,[input5]⟩,⟨doubleK4RevModes.m61516,[input6]⟩,⟨doubleK4RevModes.m22150,[input7]⟩,⟨doubleK4RevModes.m22150,[input8]⟩,⟨doubleK4RevModes.m9028,[input9]⟩,⟨doubleK4RevModes.m9028,[input10]⟩,⟨doubleK4RevModes.m60058,[input11]⟩,⟨doubleK4RevModes.m60058,[input12]⟩,⟨doubleK4RevModes.m20692,[input13]⟩,⟨doubleK4RevModes.m20692,[input14]⟩,⟨doubleK4RevModes.m7570,[input15]⟩,⟨doubleK4RevModes.m7570,[input16]⟩,⟨doubleK4RevModes.m7084,[input17]⟩,⟨doubleK4RevModes.m2710,[input18]⟩,⟨doubleK4RevModes.m1252,[input19]⟩,⟨doubleK4RevModes.m65728,[input20]⟩,⟨doubleK4RevModes.m65728,[input21]⟩,⟨doubleK4RevModes.m26362,[input22]⟩,⟨doubleK4RevModes.m26362,[input23]⟩,⟨doubleK4RevModes.m13240,[input24]⟩,⟨doubleK4RevModes.m6922,[input25]⟩,⟨doubleK4RevModes.m6922,[input26]⟩,⟨doubleK4RevModes.m2548,[input27]⟩,⟨doubleK4RevModes.m2548,[input28]⟩,⟨doubleK4RevModes.m1090,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[12]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span65890 : doubleK4RevModes.m65890.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span26524 : doubleK4RevModes.m26524.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span13402 : doubleK4RevModes.m13402.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span61516 : doubleK4RevModes.m61516.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span22150 : doubleK4RevModes.m22150.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span9028 : doubleK4RevModes.m9028.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span60058 : doubleK4RevModes.m60058.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span20692 : doubleK4RevModes.m20692.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span7570 : doubleK4RevModes.m7570.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span7084 : doubleK4RevModes.m7084.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span2710 : doubleK4RevModes.m2710.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span1252 : doubleK4RevModes.m1252.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span65728 : doubleK4RevModes.m65728.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span26362 : doubleK4RevModes.m26362.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span13240 : doubleK4RevModes.m13240.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span6922 : doubleK4RevModes.m6922.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span2548 : doubleK4RevModes.m2548.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span1090 : doubleK4RevModes.m1090.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.doubleK4RevRows2
