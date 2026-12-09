module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4Rev elementary gate -/

namespace Seven.GateBits.doubleK4RevRows1

def input0 : Chunk := ⟨0,
      wordBlock 24 21 0xb845a9c5d843cc52f458db03056d5a10b7a929808e2eed1a3548724e12ac53008e59da7472a5198681159736a998a519ab1310c5c872626c85a13646c0db03⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4RevModes.m13290.check models[12]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 40 0x10d71110e50510e5193507623546724e0c8c4e528653068e598a6359d84359d872621cac626acc72911572a06372e50574195a7422f474695a868c62868d1586a06386bd0597068e988b1198ab1998b505a11d5aa13c62a13d62ab1115ab32acab408eb8195ac0ab19c0c7a9c5c08ecc22f4cc45a9cc52f4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4RevModes.m9024.check models[12]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 28 0x86bd0598b5a9a11d5aab3286ab408eb835a9b845a9c0c7a9c5a063cc22f4056d4c0a5ad110b7a22980632eed052eed1a35487253008e59da4359db9172a46086811598a519ab12acc5c872626c85a13646c0db03⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4RevModes.m13236.check models[12]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 26 0x4a52f44b53106e9d156e9d1a6ea2606ea2749087a290b5a993068e9307629334a9b53260b54672b71910b7468ed82af4d8ab19d9aa63d9aa74d9d87200eb03015646023c8526e90349d2466e6485⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4RevModes.m7062.check models[12]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 39 0x29ea8c3506623568434e52864e52f4530762535686535711598a6359d872621cac626acc72911572e50572e51974695a868ccc86a06386bd05970711970762973286988b9198ab1998b5a9a13d62a14672ab1115ab3286ab32acab408eb8195ab845a9c0d711c0d791c5c08ec5d843cc22f4cc45a9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4RevModes.m6900.check models[12]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 40 0x2ee5053506623546723568434e0c8c4e52864e52f4530762535686598b9159d843621cac622af472911572a06372e50574195a868ccc86bd0597068e973286988b11988b9198ab1998b505a13c62a13d62ab1115ab3286ab32acab408eb845a9c0d711c0d791c5a063c5c08ec5d843c5d872cc45a9cc52f4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4RevModes.m6846.check models[12]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 48 0x4a1ad16e14d190a7a29320b5b5382bb53963b5434cd84b4cd854d1d8a9a2d8d435d8d595d9c4b5210b633286d132c6ce4206ce420ad1458da2459d956a102b6a20356a221e786b4c8087a2808d958b0b4c8b2b63a5182ba54035ac3da2d0c035d0c435d456d100bda2016b4c0256d1250d4c2540354a0ad14a102b6c1d956e221e9087a290a01eb446ceb5182bd82b63⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4RevModes.m184204.check models[12]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 40 0x4b0d4c6c634c6e94d16ee2ce90a7a290bda29284d1b439a2b73963b7434cd854d1d856d1d9a9a2d9d5953286d1458da26a2035786b4c8b0b4ca5182ba5402bac3da2d0c02bd456d100bda2016b4c254035258d95258da24a101e4b0b4c4b0b636e221e90a01e9286ce9286d1b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4RevModes.m26740.check models[12]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 38 0x256b4c4a56d16c6b4c6ee4d190bda2b43da2b7334cd856d1d9d9a232c6ce459d958087a2808d958b2b63a5102bac3da2d0c02bd456d100bda2016b4c0256d125402b254035258da24a101e4a102b4b0b4c4b0b636c1d956e221e9087a290a01e90a0359286d1b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4RevModes.m22366.check models[12]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 42 0x26e8ce49d3954a52354b6b4c6c23a26c654c90a1a290b42b92d6d1933563b418d1b433a2d8454cd858d1210b634206ce458da2808d95ac3da2d456d100bda2016b4c0256d1250d4c25402b254035258da24a0ad14a101e4a102b4b0b4c4b0b636c1d956e221e9087a290a01e90a0359286d1b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4RevModes.m60274.check models[12]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 40 0x6c6b4cb433a2b43da2d8454cd858d1210d4c3286d14206ce458da26a221e786b4c8087a28b0b4ca5182bac3da2d0c02bd0c435d456d100bda2016b4c0256d1250d4c25402b254035258d95258da24991954a0ad14b0b4c4b0b636c1d956e221e9087a290a01e9286ce9286d1b446ceb5182bd82b63d8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4RevModes.m20908.check models[12]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 37 0x6e621e6e94d190a7a290b42b9284d1b439a2b7434cd8454cd854d1d8d435d9a9a2210d4c3286d132c6ce4206ce6a2035a5101ea5402bd456d100bda2016b4c0256d1250d4c254035258d95258da24a0ad14a101e4a102b4b0b636e221e9087a290a01e90a0359286ceb5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4RevModes.m7786.check models[12]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 60 0x973963982b6398859598bbac99b5a5a5414bab4173ac33acb81559b83963b83b63b83bacb84b4cb84bacb8982bb8c435c256f2c5a163c5cdacc5dc85c5dd95c6c0cec6d8f2c6d903cc2cf2cc42cecc4daccc5d95d0a1a5d0c435d456f205583305694b0a322e0a52d60a6a8110b5a510d70210e41d29ea4429ea8135462e35694b4e1c1d535681621c1d622a33626a817290d686bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bc0aa33c0c62ecc52d6 ++
      wordBlock 24 1 0x972963⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4RevModes.m184042.check models[12]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 55 0x98a9a299aa74a99195ac3da2b33561b346a9b8199ab84b4cb8982bb89913b8c435b9b460c0cc35c256d1c5d195c5dd95c6d870cc2da2cc44e9cc4d4cce4435ced274d0a01ed45394d456d10558700a32a810e518298b9429c08d2e8cca2ec4703506663507614e0c8d530761531113598b945998a872911372a06672e5187468ca868cca86a0669707619723189732a8988b13ab1113ab32a8ab408db83561c5a066cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4RevModes.m184042.check models[12]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 57 0x98a21e98b3acab3b63ab4173ac3dacb3414bb83963b840ceb84b4cb8982bc12b63c256f2c5a19dc5d982c6c0cecc2cf2cc4daccc5595cc58f2ce4435d0a035d0a1a5d0c62ed456f2d458f2053c4405583305694b0a322e0a52d60a6a8110d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bc0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4RevModes.m26578.check models[12]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 54 0x97296399aa7499b4a9a54035ab42a8ac1d95b3448db344a9b81ad1b8991ab8c435b9c48dc0c70ac5c6a9c5d195c5dc74c6c0cec6d913c9d274cc2da2ce221eced310d456d105587010e518298b9429c08d2e8cca2ec4702ee5183506663507614e0c8d531113598b945998a859d87072911372a06672e5187468ca868cca86a0669723189732a8988b13ab1113ab32a8ab408db83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4RevModes.m26578.check models[12]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 59 0x98a1a598aa2398b3acaa322eac3dacb818f2b81963b840ceb8414bb846ceb8982bb8c435c0aa23c12b63c256f2c5a0b5c5a19dc6c0cec9a1a5cc4559cc4595cc58f2ce4435ce52d6d446f2d456f2d458f2053c4405583305694b0a322e0a52d610b5a510d70210e41d29ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bc4498aa3398b5a5a11c1da13c44a1462eab414bc0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4RevModes.m22204.check models[12]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 57 0x99b4a9ab1d1ab344a9b83595b89913b8c435b9c470b9c48dc0aa2bc0c61ec12a74c5c0b5c5c6a9c6d913c9a066c9d274cc234cce221ece448dcea266cea318d0c02bd0c435d456d10558700a32a810e518298b9429c08d2e8cca2ec4702ee5183506663507614e0c8d530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13ab32a8ab408db83561c5a066c5c08dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4RevModes.m22204.check models[12]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 56 0x86a05e9406ce95221e973363982b59a11d59a16b59ab1159ab6b59b33481c08d95c0c732c0c7acc256f2c5bc44c5d995c9d244cc44cecc45acd0a035d0c02ed446f2d458f2053c4405583305694b0a322e0a52d60a6a8110b5a510e41d29ea4429ea8135462e35694b4e1c1d4e52d6535702621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bb835a5c0aa33c0c62ec5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4RevModes.m60112.check models[12]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 51 0x77191398d91099b4a9ac3561ac3da2b8454cb86b4cb89918b8c435b9c48dc09d95c0ab18c0c70ac598a8c5a1a2cc23a2cc44e9cc454cce221eced310d0c035d456d10558700a32a810e51829c08d2e8cca2ec4702ee5183506663507614e0cca531113598b945998a859d87072911372a06672e5187468ca868cca86a066970761972318988b13988b94ab1113ab32a8ab408dc5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4RevModes.m60112.check models[12]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 56 0x98a03598a1a598b22e98b42e98b5acaa322eab40b5ac33acac3dacb818d6b840ceb844ceb846f2b8982bc256f2c5d681c9d246cc2163cc454bcc45acce221ece4435d0c02ed0c62ed456f2d458f20558330a322e0a52d610d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681621c1d622a33626a817290d674694b86bc4486bd0298aa3398b5a5a11c1da13c44a1462eab414bc0aa33c0c62ec0d702c5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4RevModes.m20746.check models[12]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 59 0x99b4a899b4a9a5101eb34488b3448db344a9b346a9b8454cb89913b8c435b9c48db9c4a8c0d310c0d710c12a74c5d8b0c6d913c9a266cc23a2cc44e9cc454cce221ece44a8ced310d0a01ed0c02bd446ced45394d456d10558700a32a810e518298b9429c08d2e8cca2ec4703507614e0c8d4e0cca530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8988b13ab32a8ab408dc5a066c5d870cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4RevModes.m20746.check models[12]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 56 0x9889a2988a0b98a83398b42e98b82b98bbacab1b59ab40b5ab4b4cac1dacb81bacb83541b83963b844ceb84b4cb84bacc12b63c5a0b5c5ada5c5c1acc5cdacc9d244cc2cf2cc45acd0c02ed446f2d456d6d456f2053c440558330a322e0a6a8110d70210e41d29ea4429ea8135462e35694b4e52d6535681535702621c1d622a33626a817290d674694b86bc4486bd0298b5a5a11c1da1462eab414bc0aa33c0c62ec5a1a5cc52d6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4RevModes.m7624.check models[12]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 53 0x98b82b99b4a9ac3da2b344a9b8199ab81b94b83b61b89918b8c435b9c48dc0c70ac5a9a2c5d195c6d910c9d270cc4d4ccc54d1ce221eced270d45394d456d10558700a32a810e51829c08d2e8cca2ec4702ee5183506663507614e0c8d4e0cca530761531113598b945998a859d87072911372a06672e5187468ca868cca9707619723189732a8988b13988b94ab1113ab32a8ab408db83561c5a066cc5394⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4RevModes.m7624.check models[12]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 44 0xd8d902d8d903d9d8706c23a26c654c6e223590a1a2b418d1b433a2b5181ed858d1210b63216b4c3286d14206ce4256d1458da26a2035786b4c808d958b0b4ca5101eac3da2d0c02bd456d100bda2016b4c0256d1250d4c254035258d9526c0ce4a0ad14a102b4b0b4c4b0b636e221e9087a290a0359286ce9286d1932163b5182bd8c435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4RevModes.m1306.check models[12]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 55 0x530d4c74634c8686d198b9a2a14b4cb814d1b81ad1b839a2c0a7a2c0ada2cc434ccc54d105bda20b6b4c12d6d12a0ad12a40ce2b0b4c2b0b632e44353407a23446ce4c1d955087a250902b5286ce52d6d1580b4c58982b609d95612b63616b4c70a01e75182b850d4c852035858d95858da285bda29406d195221e980b4c982b63a0bda2a246ceaa101eaa102baa402bb8c435c12b63c256d1c5201ec54035ce221ece4435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4RevModes.m26416.check models[12]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 56 0x3506664e0c8d626a81988b13a13c44c0d7027290d1ab414cb8454cc5a1a2cc23a230c43545182b820ad18a0ad105bda20b6b4c12d6d12a0ad12b0b632b6b4c2c0d952c0da22e44353406d13407a24c0d4c4c0da25087a252d6d1580b4c580b6358982b616b4c70902b73216375182b75221e850d4c852035858d9585bda29406ce9406d195221e980ad1a0bda2a99195aa101eb8982bb8c435c256d1c5201ec6c0cece221ece4435⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4RevModes.m1144.check models[12]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 41 0x4e14d15a0ad16216d1621ad17294d17429a274634c76221e80bda2870d4c9487a29889a2988a2398a9a298aa2398b82b98b9a298ba2ba1161ea11a2ba13a2ba13b63a1460ea14b4ca14d4ca5402ba81195ab434cb81595b839a2b83b63b84b4cc0a61ec0a7a2c0aa23c0dd95c5a05ec5a9a2c5ada2c5c0b5d446ce⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4RevModes.m6841.check models[12]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0xa11759a11b59a13daca33d02ab112bab4173b81559b83963b83b63b84b4cb84bacc0c6cec0cdacc0dd95c1d646c421a5c5a0b5c5c0b5c5cdacc5dc44c5dc85c5dd95c9d246cc2cf2cc2da5cc5595cc5d95ccc435d456d6d456f2d458f2053c440558330a322e0a52d60a6a8110d70210e41d29ea4429ea8135462e35694b4e1c1d4e52d6535681535702621c1d622a33626a817290d674694b86bd0298aa3398b5a5a11c1da13c44ab414bc0c62ec5a1a5cc52d6 ++
      wordBlock 24 4 0x868d9586a03586bdac988595⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4RevModes.m183988.check models[12]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 60 0x98b528a14b4ca14c74a14d4ca54035ab4035b3448db8448db844e9b9182bc0a61ec0c6a9c0c70ac0cc35c0d6d1c0dc35c0dd95c440cec5a01ec5ada2c5d195c9a066cc2318cc2da2cc448dcc4d4ccc5310cc5374d0c035d456d10558700a32a810e518298b942ec4703506663507614e0c8d4e0cca530761531113598b945998a859d87072911372a06672e5187468ca868cca86a0669707619723189732a8ab1113ab408db83561c5a066c5c08dc5d870cc5394 ++
      wordBlock 24 2 0x5356d198a9a2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4RevModes.m183988.check models[12]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4RevModes.m13290,[input0]⟩,⟨doubleK4RevModes.m9024,[input1]⟩,⟨doubleK4RevModes.m13236,[input2]⟩,⟨doubleK4RevModes.m7062,[input3]⟩,⟨doubleK4RevModes.m6900,[input4]⟩,⟨doubleK4RevModes.m6846,[input5]⟩,⟨doubleK4RevModes.m184204,[input6]⟩,⟨doubleK4RevModes.m26740,[input7]⟩,⟨doubleK4RevModes.m22366,[input8]⟩,⟨doubleK4RevModes.m60274,[input9]⟩,⟨doubleK4RevModes.m20908,[input10]⟩,⟨doubleK4RevModes.m7786,[input11]⟩,⟨doubleK4RevModes.m184042,[input12]⟩,⟨doubleK4RevModes.m184042,[input13]⟩,⟨doubleK4RevModes.m26578,[input14]⟩,⟨doubleK4RevModes.m26578,[input15]⟩,⟨doubleK4RevModes.m22204,[input16]⟩,⟨doubleK4RevModes.m22204,[input17]⟩,⟨doubleK4RevModes.m60112,[input18]⟩,⟨doubleK4RevModes.m60112,[input19]⟩,⟨doubleK4RevModes.m20746,[input20]⟩,⟨doubleK4RevModes.m20746,[input21]⟩,⟨doubleK4RevModes.m7624,[input22]⟩,⟨doubleK4RevModes.m7624,[input23]⟩,⟨doubleK4RevModes.m1306,[input24]⟩,⟨doubleK4RevModes.m26416,[input25]⟩,⟨doubleK4RevModes.m1144,[input26]⟩,⟨doubleK4RevModes.m6841,[input27]⟩,⟨doubleK4RevModes.m183988,[input28]⟩,⟨doubleK4RevModes.m183988,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[12]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span13290 : doubleK4RevModes.m13290.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span9024 : doubleK4RevModes.m9024.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13236 : doubleK4RevModes.m13236.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span7062 : doubleK4RevModes.m7062.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span6900 : doubleK4RevModes.m6900.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span6846 : doubleK4RevModes.m6846.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span184204 : doubleK4RevModes.m184204.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span26740 : doubleK4RevModes.m26740.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span22366 : doubleK4RevModes.m22366.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span60274 : doubleK4RevModes.m60274.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span20908 : doubleK4RevModes.m20908.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span7786 : doubleK4RevModes.m7786.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span184042 : doubleK4RevModes.m184042.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span26578 : doubleK4RevModes.m26578.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span22204 : doubleK4RevModes.m22204.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span60112 : doubleK4RevModes.m60112.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span20746 : doubleK4RevModes.m20746.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span7624 : doubleK4RevModes.m7624.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span1306 : doubleK4RevModes.m1306.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span26416 : doubleK4RevModes.m26416.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span1144 : doubleK4RevModes.m1144.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span6841 : doubleK4RevModes.m6841.Span models[12]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span183988 : doubleK4RevModes.m183988.Span models[12]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.doubleK4RevRows1
