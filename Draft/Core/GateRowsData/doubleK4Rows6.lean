module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01212
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix02211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4 elementary gate -/

namespace Seven.GateBits.doubleK4Rows6

def input0 : Chunk := ⟨0,
      wordBlock 24 57 0x81e32a81e614885ca188665488666c89dc21a18372a6666ca8e6e5ac88b1ac895eac8971ace0a1ace2e5b1e32ac2849cc28999c294b3ca96b5cd092ed10332d13b0ad282b3d2ba0ad605abd63054d630720f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d5199a62788a66750ac889eace0ecb18335b18372ca8999d10335d11ae0d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4Modes.m19966.check models[6]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 59 0x81e35388606aa1a90da6046ea60573a6059ca62946a66654aca8eeace0a1ace0e9b1a70db1ac29b1e353b1e614ba025dba606aba6253c294a6ca9aa6cab00acab98dcd390dd10333d1039dd114c4d116c5d11ae6d11b06d13b0ad13b8ad61473d615730f1a220f28c50f4a5a15954615ad2915cc111aa60c23381123540c302d2942b81142e222444a5a54b0b467540c7942c579438381954681e2228816b48d6129aca8c5aca946b1e222ca96b4cab811⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4Modes.m19966.check models[6]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 60 0xa66760ac8b72ace0a1ace8e5ace956aceb50b1ad48b1e32aba025dba606aba626bc2849cc2849ec284b3c294b3ca9625cab8b1cabd88cd092ecd3131cd3935d1032bd103abd11d31d13af0d13b32d13b90d13d31d60d99d63054d63072d63154d63556d6358bd63d880f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254e0ec6704ec68889e68dce07903357951998817358d1ae08d51998d60eca6046ba66750ace0ecb18372ca8999d63172 ++
      wordBlock 24 5 0x81d51e81d55e81d821a18372a6666c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4Modes.m6844.check models[6]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 60 0xa66453a66754a66a6aaca8eeace0d4ace0eaace154ace162ace8a6b18d31b1e213b1e353ba026aba6253c2849cca889dca9c21cab80dcab98dcd092ecd3131cd390dd102ead10333d1039ad1039dd10d29d11ac6d13b0ad13b8ad63191d63453d63c530f1a220f28c515954615cc111aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c581954681d40c81e2228816b48d6129aca946b1ad29b1e222 ++
      wordBlock 24 2 0x88570da6046e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4Modes.m6844.check models[6]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 37 0x48e7546d50e16f08ee905ca1915ce1915da19162ea91632ab58573b66154d930d4da318ada839d28292e28393150626a63026a74d49c8414b3a189310294b303425d24549c273a0a4ae6146cd09c6d092e6f085d6f500a91dc21b484b3b5852eb5e021b6606ad93131da82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4Modes.m526.check models[6]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 24 0x6f50e1b66154dab18a01a92e0294b303425d24549c273a0a4839314ae6146d092e6d09316f085d6f500a90626a91dc21b4849cb484b3b5852eb5e021da025dda026ada82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4Modes.m59542.check models[6]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 46 0x3a518a3a519c42b8b142c29d42c39d44665454b17154e0e154e15467045c6704ee68dca168dce17902ea79032a79033379439d7950e179519c81957381e32a885ca18866548d50e18d60e18d60ea8d612aa6046ea6059ca66654ac889dac8971aca8eeace154b1832ab18373b1e32aca899dcab8b1d102ead1032ad13b8ad6046ed6059cd61573d6318a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4Modes.m59380.check models[6]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 47 0x444a9a881734b1ac08ca96200f286e0f28ee1595331595731ac29d1ac39d3a518a443b0a54b17154e1546704ee67545c68897168dca168dce17902ea7903337950e181957381e32a8866548d519c8d60eaa60573a6059ca66654a66754ac88b1ac8971aca8eeace0e1ace154b18333b18373b1e32aca899dcab8b1d102ead13b8ad6046ed6059cd63171d6318a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4Modes.m20014.check models[6]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 49 0x3a31543a318a42c39d54b15454b17154e0e154e0ea54e15467045c67046e6704ee67545c68897168dca168dce17902ea79033379439d7950e179510a79518a81953381957381e32a885ca18866548d50e18d510a8d518a8d60e18d60eaa6045ca66654a66754ac889dac88b1ac8971aca8eeb18333b18373b1e32aca889dca88b1ca899dd1032ad13b8ad6046ed6059cd63054⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4Modes.m6892.check models[6]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 25 0x48b971915ce19162eab6059cda3054da839d01a92e0294b303425d24549c273a0a4839314ae6146cd09c6d092e6d09316f500a90626ab484b3b5e021b6606ad93131da025dda026adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4Modes.m574.check models[6]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 45 0xf286e0f28ee1595331595731ac29d1ac39d2328ee303b0a305ca13a31543a31713a519c42c39d443b0a44665454b15454e0e154e0ea67545c6888ee68897168dce17902ea79033379510a79518a819573885ca18d518a8d519c8d60eaa66654a66754ac889dac8971ace0e1ace0eab1832acab8b1d102ead13b8ad6046ed6059cd63154d6318a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4Modes.m59326.check models[6]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 20 0x2a98902c21203142403280903425224549c2754e448393148e6e44ab9896ccb526d093190626a915d8991e352b4849cb62d89d916e4da026ada3152⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4Modes.m184196.check models[6]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 21 0x314e403280903425224549c273a522754e44839314ab9894ae6a46cd09c6d09316f500990626a91e352b4849cb62d89b6606ada026ada96a4dab012dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4Modes.m22358.check models[6]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 23 0x6ccb566f08edb62d8bd916e5da839b03280903425224549c273a524839314ae6a46cd09c6f4a526f500990626a91dd09b4849cb5e024b62d89b66152da96a4dab012dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4Modes.m60266.check models[6]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 40 0xaca8edd1039bd13b36d61576d631720f28091594241a96a41ac2122338092354e4303a523a31523a31893a518942b98942e212444a524466a4674a126754246754e479510979518981d42481e352885d098866a48d50e48d51098d60e4ace0a4ace0e4ace152b1ad09b1e212b1e352ca96a4cab809d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4Modes.m184034.check models[6]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 39 0xd1039bd13b0ed13b36d615760f280915942415ad091a96a41ac2122338092354e4303a52305d093a31523a31893a518942b98942e212443a52444a5254b15254e152674a526754e479518981d42481e352885d098866a48d50e48d51898d60e4ace0e4b1ad09b1e352ca96a4cab989d63152d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4Modes.m26570.check models[6]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 37 0xace0ecb1e32dcab8b6d1039bd13b36d60576d615760f28090f4a5215942415ad091a96a41ac212232809305d093a31523a31893a518942b98942c21242e212443a5254b15254e0e4674a526754e47950e479518981942481e3528816a4885d098d51898d60e4b1ad09ca96a4d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4Modes.m22196.check models[6]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 34 0xace0ecb1e32dca88b6cab8b6d1039bd11b36d13b36d615760f28090f4a5215942415ad091a96a42338092354e4302d09303a523a31523a318942b98942c2124466a454b15254e0e454e152674a526754e47950e48194248816a4885d098d51898d60e4ace152⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4Modes.m60104.check models[6]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 33 0x81e32da6059ba6666daca8edb1e32dcab8b6d1039bd13b36d615760f28090f4a5215ad091a96a42338092354e4303a52305d093a518942b98942e212444a524466a454e0e454e152674a5279518981d424885d098866a48d51898d60e4b1e352ca96a4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4Modes.m20738.check models[6]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 38 0xa6666db1832dcab8b6d1039bd13b360f4a5215ad091a96a4233809302d09303a52305d093a31523a31893a518942b98942e212443a524466a454e0e454e152674a526754e47950e479518981d42481e3528816a4885d098866a48d60e4ace0e4ace152b1ad09b1e352ca96a4cab989d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4Modes.m7616.check models[6]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 24 0x48e6ec91632d0314e4032809263b52273a522754e44839314ae6a46ccb526cd09c6d50e46d518990626a91dd09b4849cb5e152b62d89b6606ab66152d916e4da026adab012dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4Modes.m1298.check models[6]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 37 0xaca8edcab8b6d6157615942415ad091ac212232809233809302d09303a52305d093a31523a31893a518942b98942e212443a524466a454b15254e0e454e152674a526754e47950e481d42481e3528816a4885d098866a48d50e48d51898d60e4ace0e4ace152b1e352cab989d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4Modes.m26408.check models[6]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 30 0x67545ba6666db1e32dcab8b6d1039b0f28090f4a521594241a96a41ac2122354e4303a52305d093a518942b989444a524466a454e152674a527950e4795189885d098866a48d60e4ace0e4ace152b1ad09b1e352ca96a4d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4Modes.m1136.check models[6]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02211.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 41 0xaca8edd1039bd13b0e0f28091594241ac2122338092354e4302d09303a523a31523a31893a518942b98942e212443a524466a454b15254e0a454e0e4674a126754e47950e479510981d42481e3528816a4885d098d51098d51898d60e4ace152b1ad09b1e212b1e352ca9624ca96a4cab809cab989d63052d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4Modes.m183980.check models[6]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 37 0xb18372ca8999d11b36d615760f280915ad091a96a41ac2122328092338092354e4303a523a31893a518942b98942c21242e212444a524466a454b152674a526754e479518981942481e3528816a4885d098866a48d50e48d51898d60e4ace0e4ace152b1e352cab989d63152d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4Modes.m65882.check models[6]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 35 0xaca8edace0ecb18372d1039bd11b36d13b36d615760f4a5215942415ad091a96a42354e4302d093a31523a518942b98942c212443a5254b15254e0e454e152674a526754e479518981942481e352885d098866a48d50e48d51898d60e4b1ad09ca96a4cab989d63152⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4Modes.m61508.check models[6]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 35 0x81e32da6059baca8edace0ecb1e32dcab8b6d13b36d605760f28090f4a5215ad091a96a41ac2122328092354e4303a52305d0942e212443a524466a454b15254e0e454e152674a526754e47951898194248816a48866a48d5189ace0e4ca96a4cab989d63152d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4Modes.m22142.check models[6]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 41 0xaca8edace0ecb18372b1e32dca8999cab8b6d1039bd13b0ed13b36d6059bd61576d6317215ad091a96a41ac2122328092354e4303a52305d093a318942c21242e212443a52444a524466a454b15254e152674a527950e479518981942481d42481e3528816a4885d098866a48d51898d60e4b1ad09cab989d63189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4Modes.m9020.check models[6]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 37 0xa6666daca8edb1e32dcab8b6d1039bd11b36d61576d631720f28090f4a5215942415ad091a96a42338092354e4302d09305d093a31523a31893a518942e212443a52444a524466a454b15254e0e4674a527950e479518981d42481e3528816a4885d098d60e4ace0e4ace152b1e352⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4Modes.m60050.check models[6]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 21 0x3280903425224549c2454a42754e448390948393148e6e46cd09c6d09316f4a5290626a915d8991e352b4849cb62d89b6606ab66152d93131da3152dab189⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4Modes.m2702.check models[6]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4Modes.m19966,[input0]⟩,⟨doubleK4Modes.m19966,[input1]⟩,⟨doubleK4Modes.m6844,[input2]⟩,⟨doubleK4Modes.m6844,[input3]⟩,⟨doubleK4Modes.m526,[input4]⟩,⟨doubleK4Modes.m59542,[input5]⟩,⟨doubleK4Modes.m59380,[input6]⟩,⟨doubleK4Modes.m20014,[input7]⟩,⟨doubleK4Modes.m6892,[input8]⟩,⟨doubleK4Modes.m574,[input9]⟩,⟨doubleK4Modes.m59326,[input10]⟩,⟨doubleK4Modes.m184196,[input11]⟩,⟨doubleK4Modes.m22358,[input12]⟩,⟨doubleK4Modes.m60266,[input13]⟩,⟨doubleK4Modes.m184034,[input14]⟩,⟨doubleK4Modes.m26570,[input15]⟩,⟨doubleK4Modes.m22196,[input16]⟩,⟨doubleK4Modes.m60104,[input17]⟩,⟨doubleK4Modes.m20738,[input18]⟩,⟨doubleK4Modes.m7616,[input19]⟩,⟨doubleK4Modes.m1298,[input20]⟩,⟨doubleK4Modes.m26408,[input21]⟩,⟨doubleK4Modes.m1136,[input22]⟩,⟨doubleK4Modes.m183980,[input23]⟩,⟨doubleK4Modes.m65882,[input24]⟩,⟨doubleK4Modes.m61508,[input25]⟩,⟨doubleK4Modes.m22142,[input26]⟩,⟨doubleK4Modes.m9020,[input27]⟩,⟨doubleK4Modes.m60050,[input28]⟩,⟨doubleK4Modes.m2702,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[6]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span19966 : doubleK4Modes.m19966.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span6844 : doubleK4Modes.m6844.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span526 : doubleK4Modes.m526.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span59542 : doubleK4Modes.m59542.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span59380 : doubleK4Modes.m59380.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span20014 : doubleK4Modes.m20014.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span6892 : doubleK4Modes.m6892.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span574 : doubleK4Modes.m574.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span59326 : doubleK4Modes.m59326.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span184196 : doubleK4Modes.m184196.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span22358 : doubleK4Modes.m22358.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span60266 : doubleK4Modes.m60266.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span184034 : doubleK4Modes.m184034.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span26570 : doubleK4Modes.m26570.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span22196 : doubleK4Modes.m22196.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span60104 : doubleK4Modes.m60104.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span20738 : doubleK4Modes.m20738.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span7616 : doubleK4Modes.m7616.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span1298 : doubleK4Modes.m1298.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span26408 : doubleK4Modes.m26408.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span1136 : doubleK4Modes.m1136.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span183980 : doubleK4Modes.m183980.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span65882 : doubleK4Modes.m65882.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span61508 : doubleK4Modes.m61508.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span22142 : doubleK4Modes.m22142.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span9020 : doubleK4Modes.m9020.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span60050 : doubleK4Modes.m60050.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span2702 : doubleK4Modes.m2702.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.doubleK4Rows6
