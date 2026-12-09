module

public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4 elementary gate -/

namespace Seven.GateBits.doubleK4Rows4

def input0 : Chunk := ⟨1,
      wordBlock 24 53 0x6adc217a425d88665d8adc218d1b2e8f505a95e0149916c5a7260cace151ad292eaf085db1cb42b1e213d002b3d01aa6d10333d1039dd11ae6d1ba0ad5b014d6046ed6318a0f1a220f28c50f4a5a15954615ad291a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c581954681d40c8816b48d6129aca946b1ad29b1e222ca96b4d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4Modes.m61564.check models[6]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 54 0x8867288ae6148d1b328f60219962e59966e5a1a92ea60999ace0a1b12d8bb1e32ab1e614ba026ac294b3c8b956cab816cab8b1caba0ad0025dd0026ad10332d1052ed13ae8d13b0ad13b32d630540f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68dce07903357951998817358d1ae08d51998d60eca66750ac889eace0ecb18372ca8999d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4Modes.m22198.check models[6]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨1,
      wordBlock 24 53 0x82d4a68f6021996129a6085da6665dace151ad292eaf085db1a70db1e353ba6253c896c5ca899dcd390dd002b3d1039dd1052ed114c4d11b2ed13b2ed5b00cd6046ed6085dd631540f1a2215ad2915cc111a96b41aa60c2328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca8c5aca946b1e222ca96b4cab811⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4Modes.m22198.check models[6]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0x8f50218f60149962e59966e09966e5ad0999af085daf6021b12d8bb1ad28b1e225b1e32ab1eb50ba026ac28999cab821cab8b1cab8b5cd0931d002b3d11b2ed13335d13b32d13d8bd5852ed5b014d60d99d61172d61556d63054d6358bd63d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba66750ac889eace0ecb18372ca8999d13b88d63172 ++
      wordBlock 24 2 0x8d68e58d692e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4Modes.m9076.check models[6]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 57 0x82d4a68ae6148d69298f606a996129a66754a726c4af085daf606ab18b2eb18d29b1a30db1e213b1eb2eba025dba6253cabcb3cd092ed0025ad01aa6d10333d10b2ed11d31d11d83d494b3d59546d6046ed60574d6059cd61d81d631710f1a220f28c515cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42c38342e222444a5a54b0b4674a5a67540c7942c581954681e2228816b48d6129aca946b1ad29cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4Modes.m9076.check models[6]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 52 0x7966e57a03727a425d88e6ec8d1b328d39319966eca766ecace0e1ad0999b12d8bb1e356ba025dcab98bcacd99cd3b88d002b3d10332d11b32d62d8bd64d99d65d990f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68cd5068dce07903357951998817358d1ae08d51998d60eca62788ace0ecb18335b18372ca889eca8999d10335d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4Modes.m60106.check models[6]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 56 0x7a43428295839916c49916c5996129a726c5a8a8c5af6022b12d81b1ba0ab1cc11b1e32eba025dba6253ca9785cd0931d0025dd10333d11ae6d11b31d11b82d5b014d61574d62d83d64c530f1a220f28c50f4a5a15954615cc111a96b41aa60c2328c523381123540c302d2942b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca8c5aca946b1e222cab811d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4Modes.m60106.check models[6]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 52 0x8ae6148d1b328d558b8d5d999966e59966eca18931af085db12d8bb162e5b1ac0bb1e356ba626aba626bc294b3c896e5ca9625cab98bd10332d60372d6045dd6059cd6085dd639560f1ae015cd501aa788302c6b3a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68cd5068dce07903357951998817358d51998d60eca66750ac889eace0ecb18335b18372ca889eca8999d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4Modes.m20740.check models[6]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 24 53 0x88672eace154ad6129af085db12d81b1ad0db1e214ba6253c896c5ca9622d01aa6d10333d11583d13b0ad19b42d5b014d63054d63174d6318a0f1a220f28c515954615ad2915cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca8c5aca946b1e222ca96b4cab811d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4Modes.m20740.check models[6]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 57 0x8d68e58d692e8d6ae88d6b2e8f500a9966e59966eca726eca766e8ad292eaf085db12d8bb1ac0bb1e356b1eb50ba0372ba606acab8b5cab98bcabcb3cd0931cd3b88d002b3d10d99d11b32d1338bd13d31d19b72d5b00ad5b014d60d98d60d99d61172d61573d63156d63556d63d8b0f1ae015cd501aa788302c6b3a27883a5199444a9e54b17254cd5054e0ec6704ec68889e68dce07903358817358d1ae08d60ecace0ecb18372ca8999⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4Modes.m7618.check models[6]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 24 54 0x82d49c996129af085db18d31b1ad0db1e353b1eb2eba025dba6253ba626ac896c5cd3931d0026ad002b3d01aa6d10333d10b2ed11d81d13b8ad5852ed5b014d6046ed63174d6318c0f1a220f28c515954615cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca946b1e222ca96b4d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4Modes.m7618.check models[6]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 37 0x48c69c48e7546f0a6a91632a919d3191eb2eb6206ada869c28393150425d50626a5ab00a5ae02163026a7484b384549c95dc21a18931ba025dba626ac2849ccd092e01a92e0294b303425d24549c273a0a4839314ae6146cd09c6d092e6f500a90626ab4849cb5e014d93131da82b3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4Modes.m7132.check models[6]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 37 0x48e7546d518a915ce19162eab60573da039d28292e2839312f502150425d50626a63026aa18931c2849c01a92e0294b303425d24549c273a0a4839314ae6146cd09c6d092e6d09316f085d6f500a90626a91dc21b4849cb484b3b5852eb5e021b6606ad93131da026ada82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4Modes.m2758.check models[6]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 38 0x48e7546f50e1915ce191dc0a91e214b6046eda3154da839d28393150425d50626a63026a8414b384549c95d00aa18931cd393101a92e0294b303425d24549c273a0a4839314ae6146cd09c6d092e6d09316f085d90626a91dc21b4849cb484b3b5852eb6606ad93131da026ada82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4Modes.m1300.check models[6]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 47 0x22d49c3931313ad00a3ad09c41b93143425d43626a473a0a47661455b01455b13155e01456606a64049c64052e64549c68085d6809317a025d7a026a7a425d7a82b37ad00a7ad09c8294b383626a8ae6148cd09c8f500a8f60218f606aa4049ca404b3ad0931ad292eaf085daf6021af606ab002b3b0626ac83931d0026ad002b3d494b3d5852ed5b014d5b131⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4Modes.m65776.check models[6]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 53 0x21a92e21b93131dc213931313ab00a3ab0143ad00a3ad09c41b93143425d43626a473a0a55b01455b13155e01455e02156606a6404b364549c68092e6adc217a025d7a026a7a425d7a82b37ad09c8294b382d49c83626a8ae6148cd09c8f500a8f50218f60218f606aa4049ca404b3a76614ad092ead0931ad292eaf085daf6021af606ab0026ab0626ac83931d0026ad002b3d4849cd484b3d5852ed5b131⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4Modes.m26410.check models[6]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 29 0x68c69c7ad09c81993182d49c83626a8cd09c8d19318d692ea404b3a62a6ab0626ac83931d11d31d494b321a52e43485d8292b38aec21ad0131d4809c0f485d15a52e1a92b3675a0a790131ac809cb1ec21cab614d6006a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4Modes.m13288.check models[6]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 50 0x618931a2849cc3026a21a92e21b93122d49c3ad02141b93143425d43626a55b01455b13156606a64052e64549c68085d6809316adc217a025d7a026a7a425d7a82b37ad00a7ad09c8294b382d49c83626a8adc218cd09c8f500a8f6021a4052ead092ead0931ad292eaf085daf6021af606ab0026ab002b3b0626ac8085dc83931d002b3d4849cd484b3d494b3d5852ed5b014d5b131⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4Modes.m6970.check models[6]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 50 0x618931a2849cc3026a21a92e21b93122d49c3931313ad00a3ad09c41b93143425d43626a47661455b01455b13155e02156606a64049c64052e6809316adc217a025d7a026a7ad00a7ad09c8294b382d49c83626a8cd09c8f500a8f60218f606aa4049ca76614ad092ead0931af085daf6021af606ab0025db0026ab002b3c8085dc80931d0026ad1ba0ad4849cd484b3d5b014d5b131⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4Modes.m2596.check models[6]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 50 0x2cd09c59313161893196606aa2849cc3026a21b93122d49c31dc213931313ad09c41b93143626a55e01456606a64052e64549c68085d6809316adc217a026a7a425d7a82b37ad09c82d49c83626a8adc218ae6148cd09c8f500a8f60148f6021a4049ca404b3a76614ad0931ad292eaf085daf606ab002b3b0626ac8085dc83931d0025dd0026ad1ba0ad4849cd494b3d5852ed5b131⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4Modes.m1138.check models[6]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 58 0x81e55681e82188692ea1852ea60b98aca0ecaca92eace0a1ace0e1ace8e5b1ad8bb1e225b1e26bb1eb56ba626bba6750c282b3c294b3ca3956ca9625cabd8bcd3131cd3b88d11b72d13b32d13d31d63054d63154d6358b0f1ae01aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba66750ac889eace0ecb18372ca8999d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4Modes.m183982.check models[6]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 60 0xa60a6aa6278da66453a66754ac892eaca981ace0a1ace0e9ace154ae085db18d31b1e213ca8cb3cab80dd10333d1039ad1039dd10b2ed11ae6d11b46d13b8ad13d31d29aa6d5052ed614c4d630b4d63171d6318a0f1a220f28c50f4a5a15954615ad2915cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b4aca8c5aca946b1e222ca96b4cab811 ++
      wordBlock 24 2 0x88692e95dc21⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4Modes.m183982.check models[6]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 60 0x7966ec81e32a81e55681e821883931885ca188666c8d692e95dc219966eca1852ea64b56a66b56ac8971aca0ecacbb72ace0e1ace956aceb50b1ba0ab1eb2eba0372c294b3caad8bcacd99cadd98cd3131d10332d14d98d14d99d2ba0ad6059cd6558b0f1ae015cd501aa788302c6b3a31723a5199444a9e54b17254e0ec67046b6704ec68889e68cd5068dce07903357951998817358d51998d60eca66750ac889eace0ecb18372ca8999d11ae0d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4Modes.m65884.check models[6]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 60 0xa66654a66754a8a946ac88eeace0a1ace8a6ae085db1e213ba025dba606aba626ac284b3c61b42c61b46ca889dcab98dcacd83cd092ecd390dd10333d10d31d11ae6d11b82d12d83d13b0ad14d81d60574d64c530f1a220f28c50f4a5a15954615ad2915cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a7942c581954681d40c81e2228816b48d6129aca8c5aca946b1ad29b1e222ca96b4d61583 ++
      wordBlock 24 3 0x95d022a6278ca6278d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4Modes.m65884.check models[6]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 60 0x6766e881e22581e32a885d3188665488666c88669c8d518a95e0219966e5a1892ea66654ac8971ac9b72acbb56ace0a1ace154b1cd50b1e225ba026ac284b3c28999cab821cd3931cd3b88d13ae0d13b32d14d99d15d8bd65d88d65d8bd65d990f1ae015cd501aa788302c6b3a31723a5199444a9e54b17254e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba62788ac889eb18335ca889eca8999d11ae0d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4Modes.m61510.check models[6]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 59 0x81b90d8839318d519c95e014996129a64b42a66654a6665da8a946ac88a6b19b42b1ba0ab1cb42b1e30dba025dba6253c294b3ca889dcab80dcacd81cd390dd10333d11ae6d11b82d12d83d13b2ed13b8ad14d81d6046ed605740f1a220f28c50f4a5a15ad2915cc111a96b41aa60c2328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c581954681e2228816b48d6129aca8c5aca946b1ad29ca96b4d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4Modes.m61510.check models[6]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 60 0x81e614885d08885d3188665488666c8d558b9966e5a1a92ea8e6e5ac8372ac8956ac8971aca8e5ace0a1b1ac21b1ad70b1e32ab1e32bba626bc282b3c28999c294b3ca9614cab816cab8b1cab8b5d10332d1052ed13b0ad2ba0ad61573d63054d6306a0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54cd5054e0ec67046b6704ec68dce07903358817358d1ae08d5199a66750ac889eace0ecb18335b18372ca8999d10335d11ae0d6046bd63172 ++
      wordBlock 24 1 0x81e32a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4Modes.m22144.check models[6]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 58 0x6b4c5381e32a885cb3a1a92ea6046ea60573a62981a66754ac88a6ace154b1a70db1e32ab1e353ba6253c294b3c29583c61583cab8a6caba0acd390dd10333d1039dd11583d116c5d11ae6d13b0ad13b8ad6046ed6085dd6318a0f1a220f4a5a15954615ad2915cc111a96b41aa60c2328c523381123540c302d293a505a42b81142c383444a5a54b0b467540c7942c58195468816b48d6129aca8c5aca946b1e222ca96b4cab811d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4Modes.m22144.check models[6]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0x88672888692ea1a92eac88e5ac8971aca89eaca8eeace0e1ace8e5ace956aceb56b1ac21b1ad70b1e225ba0372c282b3c2849cc294b3c63b70ca3956cd0931cd3b88d1038bd11b32d13b0ad13d31d13d8bd61573d63054d6358b0f1ae015cd501aa788302c6b3a31723a5199444a9e54b17254e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca62788a66750ac889eace0ecb18372ca8999d11ae0d13b88d6046bd63172 ++
      wordBlock 24 4 0x81d40b81d821881d31885d31⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4Modes.m9022.check models[6]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 60 0xace151ace154b18b2eb1a30db1ad43b1eb2eba025dba6253c284b3ca899dca8cb3ca98a6cabcb3cd092ecd0931cd390dd10333d1039ad1039dd10b2ed10d29d11ae2d11b2ed11b82d1330dd13b0ad6046ed61574d6306ad63171d63174d63181d6318ad634530f1a220f28c515954615ad2915cc111aa60c1ac3832328c523381123540c302d293a505a42b81142e222444a5a54b0b4674a5a67540c7942c581954681d40c81e2228816b48d6129b1e222ca96b4 ++
      wordBlock 24 6 0x81957381d222a66754ac88a6ac88b1ac8971⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4Modes.m9022.check models[6]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4Modes.m61564,[input0]⟩,⟨doubleK4Modes.m22198,[input1]⟩,⟨doubleK4Modes.m22198,[input2]⟩,⟨doubleK4Modes.m9076,[input3]⟩,⟨doubleK4Modes.m9076,[input4]⟩,⟨doubleK4Modes.m60106,[input5]⟩,⟨doubleK4Modes.m60106,[input6]⟩,⟨doubleK4Modes.m20740,[input7]⟩,⟨doubleK4Modes.m20740,[input8]⟩,⟨doubleK4Modes.m7618,[input9]⟩,⟨doubleK4Modes.m7618,[input10]⟩,⟨doubleK4Modes.m7132,[input11]⟩,⟨doubleK4Modes.m2758,[input12]⟩,⟨doubleK4Modes.m1300,[input13]⟩,⟨doubleK4Modes.m65776,[input14]⟩,⟨doubleK4Modes.m26410,[input15]⟩,⟨doubleK4Modes.m13288,[input16]⟩,⟨doubleK4Modes.m6970,[input17]⟩,⟨doubleK4Modes.m2596,[input18]⟩,⟨doubleK4Modes.m1138,[input19]⟩,⟨doubleK4Modes.m183982,[input20]⟩,⟨doubleK4Modes.m183982,[input21]⟩,⟨doubleK4Modes.m65884,[input22]⟩,⟨doubleK4Modes.m65884,[input23]⟩,⟨doubleK4Modes.m61510,[input24]⟩,⟨doubleK4Modes.m61510,[input25]⟩,⟨doubleK4Modes.m22144,[input26]⟩,⟨doubleK4Modes.m22144,[input27]⟩,⟨doubleK4Modes.m9022,[input28]⟩,⟨doubleK4Modes.m9022,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[6]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span61564 : doubleK4Modes.m61564.Span models[6]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span22198 : doubleK4Modes.m22198.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input1 verified1).append (ModeRow.Span.leaf input2 verified2))

theorem span9076 : doubleK4Modes.m9076.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span60106 : doubleK4Modes.m60106.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span20740 : doubleK4Modes.m20740.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span7618 : doubleK4Modes.m7618.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span7132 : doubleK4Modes.m7132.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span2758 : doubleK4Modes.m2758.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span1300 : doubleK4Modes.m1300.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span65776 : doubleK4Modes.m65776.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span26410 : doubleK4Modes.m26410.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span13288 : doubleK4Modes.m13288.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span6970 : doubleK4Modes.m6970.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span2596 : doubleK4Modes.m2596.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span1138 : doubleK4Modes.m1138.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span183982 : doubleK4Modes.m183982.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span65884 : doubleK4Modes.m65884.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span61510 : doubleK4Modes.m61510.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span22144 : doubleK4Modes.m22144.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span9022 : doubleK4Modes.m9022.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.doubleK4Rows4
