module

public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.doubleK4Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4 elementary gate -/

namespace Seven.GateBits.doubleK4Rows7

def input0 : Chunk := ⟨0,
      wordBlock 24 38 0xca8999d13b36d6059b0f280915942415ad091a96a41ac2122328092338092354e4302d09305d093a31523a518942b98942c21242e212444a524466a454b15254e0e454e152674a526754e47950e479518981d42481e3528816a4885d098866a48d50e48d5189ace152b1ad09b1e352d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4Modes.m65720.check models[6]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 39 0xcab8b6d13b36d6059b0f28090f4a5215942415ad091a96a42328092338092354e4303a52305d093a318942b98942c21242e212443a52444a524466a454b15254e152674a526754e47950e479518981d42481e352885d098866a48d50e48d51898d60e4ace0e4ace152b1ad09b1e352ca96a4d63152⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4Modes.m26354.check models[6]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 29 0x42b98942e21254e15281e352885d098866a48d50e48d51898d60e4ace0e4b1ad09ca96a4d631520f481115a50e1a92222324ec305b0e3a365542c981675a0a68c9567900ec819342a6258bac8172b1ec11cab60cd112e5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4Modes.m13232.check models[6]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 38 0xaca8edb1e32dd1039bd13b0ed13b36d615760f28090f4a5215942415ad091a96a41ac2122328092338092354e4305d093a31523a31893a518942b98942c21242e212444a524466a454e152674a526754e481d42481e3528816a4885d098866a48d51898d60e4ace0e4ace152cab989d63152⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4Modes.m6914.check models[6]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 35 0x68dc9b88672d8d60ecace0ecb1e32dcab8b6d13b36d631720f4a521594241a96a41ac212232809302d09303a523a31523a518942b98942c212444a524466a454b152674a526754e47950e481942481e3528816a4885d098d51898d60e4ace152b1e352cab989d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4Modes.m2540.check models[6]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 34 0x68897668dc9b81e32d88672d8d5199a6666daca8edb1e32dd1039bd13b0ed13b36d615760f28090f4a5215942415ad091a96a41ac212233809303a52305d093a31523a518942b98942e2124466a454e0e4674a5279518981d42481e352885d098d60e4ca96a4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4Modes.m1082.check models[6]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 33 0xa6666daca8edcab8b6d13b36d615760f280915942415ad091a96a41ac2122338092354e4302d09303a523a31523a518942b98942c212444a5254b15254e0e454e152674a526754e47950e481d42481e3528816a4885d098d60e4ace0e4b1e352cab989⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4Modes.m6752.check models[6]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 23 0x64d4e47b026a7b42527b50097b50e480549c8054a480625280626a895d898de024a4849ca4e6e4ad8931ada909ade152b2026ab22d89c90931c916e4c93931d23b52d694a4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4Modes.m65666.check models[6]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 26 0x7b42527b50097b50e480549c8054a480625280626a8916e4895d898de0248de152a4849ca4e6e4ada909ade024ade152b2026ab2626ac90931c93931d2026ad23b52d6849cd694a4d6b012d6b189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4Modes.m2486.check models[6]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 23 0x64d49c7b42527b50097b50e480549c8054a480626a8916e48dd0248de0248de152a4849ca4e6e4ad8931ade152b22d89b26352c90931c916e4c93989d2026ad694a4d6b189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4Modes.m6698.check models[6]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 23 0x273a12273a522754242754e44839314ab9894ae6244ae6a46d09316d51896f4a5290626a91dc0991dd0991e352b4849cb4e0e4b5ad09b62d89da026ada3152da96a4dab009⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4Modes.m20180.check models[6]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 34 0x88672da6059baca8edcab8b6d1039bd13b36d6059b0f28090f4a1215942415ac091a96a42354e4305d093a31523a518942b98942e212444a5254e0e454e152674a1279510981d42481e2128d51898d60e4ace0a4b1ac09b1e352ca9624cab989d63152d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4Modes.m20018.check models[6]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 25 0x24549c2454a4273a5248390948393148e6a448e6e44ab8096d09316d51896f4a126f4a526f50e490626a915d8991dc0991e212b4e0e4b5ad09b6606ab66152d93131da3152da96a4dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4Modes.m578.check models[6]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 35 0xaca8edb1e32dcab8b6d11b36d13b360f4a1215942415ac091ac2122338092354e4303a523a31523a518942b98942c212444a524466a454e0e454e152674a126754e479518981d42481e21281e3528816a48866a48d5109ace0e4ace152b1ac09ca9624d63152d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4Modes.m59330.check models[6]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 36 0x81e32da6666dac8976b1e32dcab8b6d1032dd1039bd13b36d6059bd615760f28090f4a1215942415ac091a96a42338092354e4305d093a518942e212444a5254e0e454e152674a126754247950e479518981d4248866a48d51098d5189ace152b1ad09b1e352ca9624d63152⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4Modes.m19964.check models[6]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 38 0xaca8edb1e32dca88b6d1032dd6059bd615760f28090f4a1215ac091a96241ac212232809233809303a523a31523a31893a518942b98942c212443a524466a454b15254e0e454e152674a126754e47950e479518981942481d42481e3528816a4885d09ace0e4ace152b1ac09b1e352ca9624⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4Modes.m6842.check models[6]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 25 0x24549c2454a4273a5248390948393148e6a448e6e44ab8096d09316d51896f4a126f4a526f50e490626a915d8991dc0991e212b4e0e4b5ad09b6606ab66152d93131da3152da96a4dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4Modes.m524.check models[6]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 35 0x67545ba6666dac8976ace0ecb1e32dcab8b6d13b36d6059bd631720f28090f4a120f4a5215942415ac0915ad091a96a41ac2122354242354e4303a52305d093a31523a518942b98942e212444a5254e0e454e152674a1279518981d42481e352885d098d60e4ca9624⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4Modes.m362.check models[6]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 25 0x7b42127b42527b50e48054a480625280626a895d09895d898dd1098de0248de152a4849ca4e6a4a4e6e4ada809ade024ade152b22d89b2626ab26352c93909d2026ad23b52d6b009d6b189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4Modes.m308.check models[6]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 23 0x91e32db62d8bda829b032809034252273a122754e44839314ab8094ae6246d09316f4a526f50096f50246f50e491dc09b4849cb62d89b6606ab66152da026adab012dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4Modes.m59540.check models[6]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 36 0xb1e32dca8999d13b36d6059bd61576d631720f280915942415ad091a96241a96a41ac2122338092354e4303a523a31523a318942b80942c21242e212444a524466a454e0e454e152674a1279518981942481d42481e3528816a48d50e48d5189ace152b1ac09ca9624d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4Modes.m59378.check models[6]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 34 0x88672da6059baca8edcab8b6d1039bd13b36d6059b0f28090f4a1215942415ac091a96a42354e4305d093a31523a518942b98942e212444a5254e0e454e152674a1279510981d42481e2128d51898d60e4ace0a4b1ac09b1e352ca9624cab989d63152d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4Modes.m20012.check models[6]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 40 0xac8976ace0ecb18372b1e32dca8999cab8b6d1032dd1039bd13b36d6059bd61576d631720f28090f4a120f4a5215942415ac0915ad091a96241ac2122328092338092354e4302d09303a523a31523a31893a518942b98942c21242e212443a524466a454e0e454e1526754e47950e479510981d42481e212⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4Modes.m6890.check models[6]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 24 0x314e40328090342122454a4273a1248393148e6a448e6e44ab9896ccb526cd0a46d50e46d51896f4a5290626a915d8991dc0991e212b4e0e4b62d89b66152da3152da9624dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4Modes.m572.check models[6]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 31 0xace0ecd13b36d631720f4a521a96242338092354e4303a52305d093a31523a518942b98942e212444a5254e0e454e152674a126754e479510979518981d42481e352885d098866a48d60e4ace152b1ac09b1e212ca9624cab809d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4Modes.m410.check models[6]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 35 0xaca8edb1e32dcab8b6d11b36d13b360f4a1215942415ac091ac2122338092354e4303a523a31523a518942b98942c212444a524466a454e0e454e152674a126754e479518981d42481e21281e3528816a48866a48d5109ace0e4ace152b1ac09ca9624d63152d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4Modes.m59324.check models[6]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 24 0x314e40328090342122454a4273a1248393148e6a448e6e44ab9896ccb526cd0a46d50e46d51896f4a5290626a915d8991dc0991e212b4e0e4b62d89b66152da3152da9624dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4Modes.m518.check models[6]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 34 0x67545ba6666daca8edace0ecb1e32dcab8b6d13b36d61576d631720f28090f4a120f4a5215942415ac0915ad091a96a41ac2122354242354e4303a52305d093a31523a518942b98942e212444a5254e0e454e15279518981d42481e352885d098d60e4ca9624⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4Modes.m356.check models[6]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4Modes.m65720,[input0]⟩,⟨doubleK4Modes.m26354,[input1]⟩,⟨doubleK4Modes.m13232,[input2]⟩,⟨doubleK4Modes.m6914,[input3]⟩,⟨doubleK4Modes.m2540,[input4]⟩,⟨doubleK4Modes.m1082,[input5]⟩,⟨doubleK4Modes.m6752,[input6]⟩,⟨doubleK4Modes.m65666,[input7]⟩,⟨doubleK4Modes.m2486,[input8]⟩,⟨doubleK4Modes.m6698,[input9]⟩,⟨doubleK4Modes.m20180,[input10]⟩,⟨doubleK4Modes.m20018,[input11]⟩,⟨doubleK4Modes.m578,[input12]⟩,⟨doubleK4Modes.m59330,[input13]⟩,⟨doubleK4Modes.m19964,[input14]⟩,⟨doubleK4Modes.m6842,[input15]⟩,⟨doubleK4Modes.m524,[input16]⟩,⟨doubleK4Modes.m362,[input17]⟩,⟨doubleK4Modes.m308,[input18]⟩,⟨doubleK4Modes.m59540,[input19]⟩,⟨doubleK4Modes.m59378,[input20]⟩,⟨doubleK4Modes.m20012,[input21]⟩,⟨doubleK4Modes.m6890,[input22]⟩,⟨doubleK4Modes.m572,[input23]⟩,⟨doubleK4Modes.m410,[input24]⟩,⟨doubleK4Modes.m59324,[input25]⟩,⟨doubleK4Modes.m518,[input26]⟩,⟨doubleK4Modes.m356,[input27]⟩]

theorem checked : groups.all (fun g => g.check models[6]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27]

theorem span65720 : doubleK4Modes.m65720.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span26354 : doubleK4Modes.m26354.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13232 : doubleK4Modes.m13232.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span6914 : doubleK4Modes.m6914.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span2540 : doubleK4Modes.m2540.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span1082 : doubleK4Modes.m1082.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span6752 : doubleK4Modes.m6752.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span65666 : doubleK4Modes.m65666.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span2486 : doubleK4Modes.m2486.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span6698 : doubleK4Modes.m6698.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span20180 : doubleK4Modes.m20180.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span20018 : doubleK4Modes.m20018.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span578 : doubleK4Modes.m578.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span59330 : doubleK4Modes.m59330.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span19964 : doubleK4Modes.m19964.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span6842 : doubleK4Modes.m6842.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span524 : doubleK4Modes.m524.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span362 : doubleK4Modes.m362.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span308 : doubleK4Modes.m308.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span59540 : doubleK4Modes.m59540.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span59378 : doubleK4Modes.m59378.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span20012 : doubleK4Modes.m20012.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span6890 : doubleK4Modes.m6890.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span572 : doubleK4Modes.m572.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span410 : doubleK4Modes.m410.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span59324 : doubleK4Modes.m59324.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span518 : doubleK4Modes.m518.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span356 : doubleK4Modes.m356.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

end Seven.GateBits.doubleK4Rows7
