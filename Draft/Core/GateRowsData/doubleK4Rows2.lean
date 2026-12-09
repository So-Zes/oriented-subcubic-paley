module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4 elementary gate -/

namespace Seven.GateBits.doubleK4Rows2

def input0 : Chunk := ⟨0,
      wordBlock 24 56 0x7966ec81e55681e92e88585d88666595e01495e021a66a6aa66b56aca8aeacbb56acbb72ace956b1eb2eb1eb56ba6750c294b3cabd8bcadd8bcd3b88d103abd13d8bd2ba0ad614730f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d5199a6046ba62788a66750ace0ecb18372ca8999d10335d11ae0d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4Modes.m65890.check models[6]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 58 0x81e52e89dc2189e6148d18c58d51a18d590d8d61a1a60a6aa62645a66453a8a946ace162ace8a6aceaa6b1ba0ab1cc11ba025dba026aba606ac294a6ca9634caa60ccab991cadc21d10d29d11d83d1330dd13d31d14d83d29aa6d63c530f1a220f28c50f4a5a15954615cc111aa60c1ac38323381123540c302d293a505a42c38342e222444a5a54b0b4674a5a67540c7942c581954681d40c81e2228816b48d6129b1ad29b1e222ca96b4d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4Modes.m65890.check models[6]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 59 0x81e92e81e95688585d88666588692ea1892ea1a92eac8372aca0ecace8e5aceae0aceb56b0e2e5b1e750ba6750c28999c294b3c63b56cabd8bd13335d13d8bd6025dd63d50d63d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba62788a66750ac889eace0ecb18335b18372ca8999d10335d11ae0d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4Modes.m26524.check models[6]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨1,
      wordBlock 24 56 0x81d30d88612989dc218c1aa68d61a1a62645a62981a66453a66a6aac88aeace0d4ace162ace8a6ae085db1e614ba026aba606aca8cb3ca9d83caba0ad10b2ed10d31d116c5d11d31d13131d13d31d29a22d6314a0f1a220f28c515954615ad2915cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b467540c7942c581d40c81e2228d6129b1ad29b1e222ca96b4cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4Modes.m26524.check models[6]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 46 0x3a565d42b2b342b41442b4b342e41442e82144465d44652e54b4b354bcb354c09c54c49c67065d67441468869c688cb368c69c81982181d20a81d82181e52e81e821881931881d3188585d8d692e8d6b2ea6065da60a6aa62a6ab1ab2eb1eb2eca8cb3cabcb3d10b2ed10d31d13d310f485d15a52e1a92b3675a0a790131ac809cb1ec21cab614d6006a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4Modes.m13402.check models[6]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 60 0x81d55e88292e88665d88666595e01495e0219966e5a1892ea667a8ac88f5aca89eaca8aeacbb72ba025dba026bba6750c284b3c28999c294b3cadd8bcd3b88d13b16d13b90d15d8bd615560f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca62788a66750ac889eace0ecb18335b18372ca889eca8999d10335d11ae0d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4Modes.m61516.check models[6]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 51 0x54b0d454b14a54e0d46888a67951a189dc218c509c8d290d8d51a18d61a1a1a90da60453a64b46ace09cb1cc11ba626aca89a9d1030dd11b06d282b3d60453d64c530f1a220f4a5a15954615ad2915cc111a96b41aa60c2328c523381123540c302d293a505a42b81142e222444a5a54b0b4674a5a67540c7942c579438381954681d40c8816b48d6129aca946b1ad29b1e222ca96b4cab811⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4Modes.m61516.check models[6]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 60 0x88606a88666595e021a1892ea60999ac84ecac88f5ace0acb0ace8b1ac21b1ad70b1e22ab1e750ba025dba0372ba6750c284b3c28999c294b3c63b72ca9614cab821cabb88cd3935cd3b88d102f5d61556d61770d6314a0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca62788a66750ac889eace0ecb18372ca8999d10335d11ae0d13b88d6046b ++
      wordBlock 24 4 0x68dd5881d55e81e20a81e750⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4Modes.m22150.check models[6]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 60 0x81e61489dc2189e6148c1aa68d15838d51a18d61918d61a1a1a90da60453a62d83a6606aac88a6ae085dae606ab1ac29b1e614ba6253c294a6ca88a6ca9aa6cab831cab991cd3931d1030dd11b06d13131d5052ed60453d61453d6314ad631910f1a220f28c50f4a5a15954615ad2915cc111a96b41aa60c2328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b467540c7942c581d40c81e2228816b48d6129aca8c5b1ad29b1e222cab811⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4Modes.m22150.check models[6]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 60 0xaca89eaca8e5aceae0aceb56b1822ab1ad31b1eb2eb1eb56ba626bba6750c294b3ca1770ca3956ca8831ca8cb3cabcb3cabd8bcd0999cd3935cd3b88d13af0d13b90d13d31d13d8bd6146bd6358bd63d50d63d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba62788a66750ac889eace0ecb18372ca8999d11ae0d13b88d6046bd63172 ++
      wordBlock 24 8 0x81e92e88169c886665a1852ea62798ac88f5ac895eaca0ec⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4Modes.m9028.check models[6]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 59 0x8c1aa68d51a18d590d8d61a1a60a6aa6265da6665da66a6aac88a6aca8cdace0d4ace162b18d29b1a30db1ac29b1e22aba025dba026aba606ac2849cca969cca98a6cd092ed1030dd10b2ed10d31d11d31d11d83d1330dd29aa6d60453d6306ad6314ad631910f1a220f28c515954615ad2915cc111aa60c1ac3832328c523381123540c3a505a42c38342e222444a5a54b0b4674a5a67540c7942c581d40c8816b48d6129b1ad29b1e222cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4Modes.m9028.check models[6]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 60 0x81e35081e35688292e95d00a95e01495e0219966e5a1892ea1a92eac8970acbb56acbb72accb56ace0acae085db1e22aba025dba6750c294b3cacd99cadd8bcadd99d12d8bd2ba0ad61570d6318bd65d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba62788a66750ac889eace0ecb18335ca889eca8999d10335d13b88d63172 ++
      wordBlock 24 1 0x81e214⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4Modes.m60058.check models[6]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨1,
      wordBlock 24 52 0x5494a6674a5368dc9c6b4c5381d50d89dc2189e6148d09318d290d8d60d48d61a1a5a70da64b46a6666aace0a6ace0d4b1ba0ab1cc11ca9634cadc21d1032ed12d81d13b31d142c5d29aa6d631910f1a220f28c50f4a5a15954615cc111aa60c1ac38323381123540c302d293a505a42c38342e222444a5a54b0b467540c7942c581d40c8816b48d6129aca8c5aca946b1ad29b1e222ca96b4d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4Modes.m60058.check models[6]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 56 0x63425d81e750885c8b88606a88666588672ea18372a1a92eac82b3ac8972b1ac0ab1ad48b1e750ba025dc282b3c28999c294b3ca97a0cab8b3cabb88cd092ed102f5d103abd104ecd116e5d605abd6085d0f1ae015cd501aa788302c6b3a27883a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68cd5068dce07951998817358d1ae08d5199a6046ba62788a66750ace0ecb18335b18372ca8999d11ae0d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4Modes.m20692.check models[6]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨1,
      wordBlock 24 55 0x79510d81d50d84549c8454a689dc2189e6148d1b318d60d48d61a1a5e614a62781a62946aca8aeace0a6ace0d4b1ac29b1e022ca9634cab991caba0ad116c5d13131d29aa6d630530f1a220f28c515954615cc111aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129b1ad29b1e222ca96b4cab811d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4Modes.m20692.check models[6]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 60 0xa1a92eac8a9eace156ace8e5ace956aceae0aceb50b1eb2eb1eb56ba025dba606aba626bc282b3c294b3ca88b3ca9821cab98bcabd8bcd092ecd3b88d102f5d11ba0d11d31d13335d13af0d60c6bd60d99d61570d61d70d6358bd63d500f1ae015cd501aa788302c6b3a27883a3172444a9e54b17254cd5054e0ec67046b6704ec68889e68dce07903357951998817358d1ae08d51998d60eca6046ba62788a66750ace0ecb18335b18372ca8999d13b88d63172 ++
      wordBlock 24 4 0x81d20a81e556885c5d885c8b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4Modes.m7570.check models[6]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 24 60 0xa62b46a66453a6666aa66a6aac88b3ace0d4ace8a6b1822ab18d29b1a30db1ac0ab1ac29ba025dba606aba6253ba626ac294a6c61583ca9621ca98a6cd092ecd390dd1032ed10d31d11ac4d11b06d11b83d1330dd13b31d13d31d29a22d2ba0ad63c530f1a220f4a5a15954615ad2915cc111aa60c1ac3832328c523381123540c302d293a505a42b81142e22254b0b4674a5a67540c7942c579438381d40c81e2228816b48d6129aca8c5aca946b1ad29d61583 ++
      wordBlock 24 6 0x6b4c538d61a195e022a60a6aa62781a62a6a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4Modes.m7570.check models[6]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 48 0x48465d48e6d46f585d901cb3915da1916b2e919c2191d20a91eb2eb5a00ab5e52edab2b328292e2f301450425d50626a5ae02163026a7484b374d49c84549ca1852ea18931a1a92eba026aba606ac282b3c2849cc294b3cd0931cd313101a92e0294b303425d24549c273a0a4839314ae6146d092e6f085d6f500a91dc21b484b3b5852eb5e021da025dda82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4Modes.m7084.check models[6]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 44 0xd916c5da3172dab0b426265d27265d48ccb348e69c911b2e915d3191e20a91e22ab661a1d930d428292e50626a63026a63425d7484b38414b395e021a1892ea18931ba025dc2849cc294b3cd092e01a92e0294b303425d24549c273a0a4839314ae6146cd09c6f085d6f500a91dc21b484b3b5852eb5e014b6606ada026ada82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4Modes.m2710.check models[6]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 45 0x919b46919b72b62d83b62d8bd916e524272e484c5d48672e901ab391e22ab661a1d930d42f3a0a2f500a50425d5ae02163425d7484b374d09c8414b395dc21a1a92eba025dc2849ccd3131cd393101a92e0294b3273a0a4839314ae6146cd09c6d092e6d09316f085d6f502190626a91dc21b4849cb5852eb5e014b6606ada025dda026ada82b3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4Modes.m1252.check models[6]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 57 0x89e7508add998ae6148f60ecaceb56af085daf60ecb162e5b1bb56b1bb72b1cd50b1e22ab1eb2eb1eb56ca3956cabd8bd15d8bd282b3d5b172d61473d6358bd64d99d6558b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba62788a66750ac889eace0ecb18335ca889eca8999d10335d11ae0d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4Modes.m65728.check models[6]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 50 0x8d61a1ad0931ae2981ae606aaf606ab082b3b12d83b1ac29b1ba0ab1e362ca9c21cadc21d002b3d11b06d1330dd19a22d4849cd484b4d494a6d5b131d6314ad634530f1a220f28c515954615cc111aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c581954681d40c81e2228816b48d6129aca946b1ad29b1e222cab811⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4Modes.m65728.check models[6]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 55 0x8d6ae08d6b2ea66a6aa66b56b0e2e5b1852eb1ad48b1e22aca3956ca97a0caba0acabb88cabd8bd13d8bd1bb72d282b3d2ba0ad2bb88d4b172d5b131d6025dd60372d61172d63d50d63d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba62788a66750ac889eace0ecb18335ca8999d11ae0d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4Modes.m26362.check models[6]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 53 0xa76614ad290dae606aaf606ab1a70db1ac29b1e614ca085dca9a22caba0ad002b3d01aa6d10d31d11b06d13131d4849cd494a6d51583d5b014d61d83d6314ad63191d63c530f1a220f28c515954615cc111a96b41aa60c1ac3832328c523381123540c3a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca946b1ad29b1e222cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4Modes.m26362.check models[6]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 46 0x3a226a3a565d42b4b342e82144652e54b4b354bcb354c09c54c49c67441467465d68869c688cb368d69c81d20a81e52e81e92e881931881cb3881d3188585d8d11318d19318d692e8d6b2ea6065da62a6aa66a6ab18b2eb1aa0ab1ab2eca8cb3ca9cb3cabcb3d10b2ed10d31d11d310f485d15a52e1a92b3675a0a790131ac809cb1ec21cab614d6006a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4Modes.m13240.check models[6]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 59 0x82d58b8add998ae6148f606a9966e5a5e614ac8b72acaae8aceb56af6014af60ecb002b3b0ace8b1eb2eb1eb56ba626bba6750c294b3c8092ec8b956ca1770cabd8bd0025dd282b3d2ba0ad4b172d5852ed5b00ad60d99d63d8b0f1ae015cd501aa788302c6b3a27883a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d5199a6046ba62788a66750ace0ecca8999d10335d11ae0d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4Modes.m6922.check models[6]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 55 0x8ae6148c606aa4270da7260ca76614ad290dad6129ae606aaf085db18d31b1ac29b1e362ba606ac61b46ca8cb3d0026ad01aa6d10d31d11b06d13d31d1ba0ad4849cd494a6d59546d6314ad63c530f1a220f28c515954615cc111aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c79438381954681d40c81e2228816b48d6129aca946b1ad29b1e222cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4Modes.m6922.check models[6]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 60 0x9966e5a404b3a766e5aca8e5af6014af6021b0025db002b3b162e5b1ac21b1e22aba025dba6750c294b3c63b56c8092eca9614cab821d002b3d00335d13af0d1bb56d1bb72d2ba0ad494b3d5052ed5852ed5b00ad6055ed605abd6146b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07951998817358d1ae08d5199a6046ba66750ac889eace0ecb18335b18372ca889ed11ae0d13b88d63172 ++
      wordBlock 24 3 0x8f60148f606a8f60ec⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4Modes.m2548.check models[6]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 24 55 0x7ad09c885d3188669c88670d8ae614a60453a7260ca8a946ace09cace0d4ad0931ad290dae606ab06253b0626ab12d29b1ad31ba026aca9684cab831d0025dd01aa6d1030dd1ba0ad29aa6d4849cd53131d5b014d6306a0f1a220f4a5a15ad2915cc111a96b41aa60c2328c523381123540c302d293a505a42b81142c383444a5a54b0b4674a5a67540c79438381954681e2228816b48d6129b1e222ca96b4cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4Modes.m2548.check models[6]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 60 0x8ae6148f60ec9966e09966e5a5e614a766ecac8972af6014af60ecb0025db002b3b1e32eb1e350ba025dc28999c294b3c8092eca1770d0025dd102f5d103abd2ba0ad2bb88d484ecd5052ed5b014d5b172d60598d60599d605abd631560f1ae015cd501aa788302c6b3a27883a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba66750ac889eace0ecca8999d10335d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4Modes.m1090.check models[6]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4Modes.m65890,[input0]⟩,⟨doubleK4Modes.m65890,[input1]⟩,⟨doubleK4Modes.m26524,[input2]⟩,⟨doubleK4Modes.m26524,[input3]⟩,⟨doubleK4Modes.m13402,[input4]⟩,⟨doubleK4Modes.m61516,[input5]⟩,⟨doubleK4Modes.m61516,[input6]⟩,⟨doubleK4Modes.m22150,[input7]⟩,⟨doubleK4Modes.m22150,[input8]⟩,⟨doubleK4Modes.m9028,[input9]⟩,⟨doubleK4Modes.m9028,[input10]⟩,⟨doubleK4Modes.m60058,[input11]⟩,⟨doubleK4Modes.m60058,[input12]⟩,⟨doubleK4Modes.m20692,[input13]⟩,⟨doubleK4Modes.m20692,[input14]⟩,⟨doubleK4Modes.m7570,[input15]⟩,⟨doubleK4Modes.m7570,[input16]⟩,⟨doubleK4Modes.m7084,[input17]⟩,⟨doubleK4Modes.m2710,[input18]⟩,⟨doubleK4Modes.m1252,[input19]⟩,⟨doubleK4Modes.m65728,[input20]⟩,⟨doubleK4Modes.m65728,[input21]⟩,⟨doubleK4Modes.m26362,[input22]⟩,⟨doubleK4Modes.m26362,[input23]⟩,⟨doubleK4Modes.m13240,[input24]⟩,⟨doubleK4Modes.m6922,[input25]⟩,⟨doubleK4Modes.m6922,[input26]⟩,⟨doubleK4Modes.m2548,[input27]⟩,⟨doubleK4Modes.m2548,[input28]⟩,⟨doubleK4Modes.m1090,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[6]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span65890 : doubleK4Modes.m65890.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span26524 : doubleK4Modes.m26524.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input2 verified2).append (ModeRow.Span.leaf input3 verified3))

theorem span13402 : doubleK4Modes.m13402.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span61516 : doubleK4Modes.m61516.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span22150 : doubleK4Modes.m22150.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span9028 : doubleK4Modes.m9028.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span60058 : doubleK4Modes.m60058.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span20692 : doubleK4Modes.m20692.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span7570 : doubleK4Modes.m7570.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span7084 : doubleK4Modes.m7084.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span2710 : doubleK4Modes.m2710.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span1252 : doubleK4Modes.m1252.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span65728 : doubleK4Modes.m65728.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span26362 : doubleK4Modes.m26362.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span13240 : doubleK4Modes.m13240.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span6922 : doubleK4Modes.m6922.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span2548 : doubleK4Modes.m2548.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span1090 : doubleK4Modes.m1090.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.doubleK4Rows2
