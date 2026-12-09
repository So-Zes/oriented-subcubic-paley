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
public import Draft.Core.GateRowsData.doubleK4Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4 elementary gate -/

namespace Seven.GateBits.doubleK4Rows3

def input0 : Chunk := ⟨1,
      wordBlock 24 57 0x83626a885c9c88666a8adc218ae6148d60d48d61a1a4270da5a70da6666aa76614ace0a6b06253b12d83b1ac29ba6253c8390dc896c5ca085dca96a6d0025dd01aa6d11b83d13b31d29aa6d4849cd494a6d495460f1a220f4a5a15954615cc111aa60c2328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca8c5b1ad29b1e222d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4Modes.m1090.check models[6]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 55 0x23585d42b2b381e52eb1eb2ecabcb30c292e1414b365852e79d021a684b3aee021b282b3cb085dd730140d292e1a425d21a92e22d49c31ba0a3931313ab00a41b93143425d47661455b01455e02156606a64049c6404b368092e6809316adc217a026a7a425d7a82b37ad0218adc218ae6148cd09c8f500aa404b3a4052ea76614ad092ead0931af085daf6021b0025dc8092ed0025dd0026ad1ba0ad4849cd494b3d5b014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4Modes.m6760.check models[6]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 41 0x89692ea494b3adab2ed2425dd6bcb30da92e20292e20393120549c3b30143b502140393140425d40626a56b01456e0216484b364d49c69092e7b025d7b026a7b425d7b500a8014b380549c80626a8dd00a8de0148de021a4849cad892ead8931ada92eb2025db2626ac9092ec90931c93931d2025dd684b3d694b3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4Modes.m65674.check models[6]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 39 0xc916c5d23b887b465d7b565dadab2ed69cb3d6bcb3335c2146e6146b5c217882b389dc2189e614a5e614ae085dd2ba0ad5052e20292e3b301440393140425d64d49c7b425d7b500a8014b380549c80626a8dd00aa484b3ad8931ada92eade014b2626ac9092ec93931d2025dd6849cd694b3d6b014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4Modes.m26308.check models[6]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 26 0x7b565dadeb2ed6bcb30f485d15a52e1a92b37b425d7b502180549c80626aa4849ca484b3ac809cad892eb1ec21b2626ac9092ec90931c93931cab614d2025dd6006a20252e40485d56ec218dda0a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4Modes.m13186.check models[6]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 41 0xc9390dd23b887b565dadeb2ed6bcb36b085d6b5c21a5852ea5e614d282b3d2ba0a0da92e1694b31b425d20292e20393120549c3b30143b502140425d56b00a56e02164849c6484b36909317b025d7b026a7b50218014b38dd00a8de014ad892ead8931ade014b2025db2026ac9092ec93931d6849cd684b3d6b00a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4Modes.m6868.check models[6]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 38 0xd21b46d23b72694d31a4a69ca5e614d282b3d2ba0a0da92e1694b31b425d20292e20393120549c3b300a3b301440425d56e01456e0216484b364d49c69092e7b425d7b50218014b380549c8dd00a8de021a4849ca484b3ad8931ade014b2025dc9092ec90931d2025dd684b3d6b00ad6b014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4Modes.m2494.check models[6]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 44 0x64cb568d9b70ada929b22d8bc916e5c9390dd694b4325c5d44bab389672e333a0a6b085d7882b389dc21a5852eb082b3ca085dd282b3d2ba0ad5052e0da92e1694b31b425d20292e3b502140393140425d56b00a64d49c69092e7b026a7b500a7b502180549c80626a8de021a484b3ad8931ade014b2025db2626ac93931d2025dd6b014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4Modes.m1036.check models[6]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 44 0xc9390dd23b887b565dadeb2ed6bcb37882b389e614ae085dd5052e0da92e1694b31b425d20292e20393120549c3b30143b502140393140425d40626a56e01464849c6484b364d49c69092e6909317b025d7b50218014b380549c80626a8dd00a8de014a484b3ad892ead8931ade014b2025db2026ac9092ec93931d6849cd684b3d6b00a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4Modes.m6706.check models[6]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 21 0x273a4a2754dc4ab9b14ae6946c896e6d09b16d51216f504a6f50dc91dd2191e36ab484dcb4e094b5e121b605b3b6616ad902ddda036ada304adab094dab1b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4Modes.m20188.check models[6]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 33 0x67047381d41cb1831db1e22aca88aecab831d1031dd6314a303a4a305d213a31b13a504a443a4a44669454e09454e16a6754dc6888dd68896e7903b379512181e36a885d218866948d50dc8d6121a6056ea605b3ac88ddb1e36ad102ddd103b3d631b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4Modes.m20026.check models[6]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 33 0x42e22a79431d81d41cb1822ab1831db1e22acab831d61473d6314a2354dc303a4a305d213a504a42b9b1443a4a44669454b09454e16a6704dc6754dc68896e7903b37950dc79512181e36a885d218866948d6121a6056ea605b3ac88ddace094d103b3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4Modes.m59338.check models[6]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 32 0x67047381d41cb1831dca88ae303a4a305d213a31b13a504a42b9b1443a4a54e09454e16a6754dc6888dd7903b37942dd79512181e36a885d218866948d50dca6056eac88ddaca96eace094b1e36acab9b1d102ddd103b3d6056ed6304ad631b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4Modes.m19972.check models[6]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 24 37 0x3a51a154b14a81d41c8d61a1b1831dca88ae2354dc303a4a305d213a31b13a504a42b9b1443a4a44669454b09454e16a6888dd68896e7903b37942dd79512181e36a885d218866948d50dc8d6121a6056eac88ddaca96eace094b1e36acab9b1d102ddd103b3d6056ed6304ad631b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4Modes.m6850.check models[6]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 18 0x1a96e0295b30342dd263a4a273a4a48e6944ab9b16c896e6d09b16d50dc6f504a915d21b4e094b5e121b5e16ad902ddda036ada31b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4Modes.m532.check models[6]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 35 0x6f0a6ab60573b6206ab66154da318ada869c28292e50425d5ae02163026a74d49c8414b395e014a1852ea18931c282b3c2849c01a92e0294b303425d24549c273a0a4839314ae6146cd09c6d09316f085d6f500a90626a91dc21b5852eb5e021d93131da82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4Modes.m184198.check models[6]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 41 0x6f606ab6206adad09c2f30142f502150425d5ab0145ae02163026a63425d74849c7484b374d49c8414b384549c95d00aa18931a1a92eba025dba026aba606aba626ac2849cc294b3cd092ecd0931cd393101a92e24549c273a0a4839314ae6146d09316f500a90626a91dc21b4849cb5e021d93131da026adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4Modes.m66100.check models[6]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 36 0x4ae69c6f50e16f606a915ce1b4acb3b5b131b66154da425ddab18adad09c50425d63425d8414b3a18931c294b301a92e0294b303425d24549c273a0a4839314ae6146cd09c6d09316f085d6f500a90626a91dc21b4849cb5852eb5e021b6606ad93131da026ada82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4Modes.m61726.check models[6]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 36 0x6f50e1915ce1919b2eb5ac21b60573da9614da969cdab18a63026a74849c8414b3ba026ac2849c01a92e0294b303425d24549c273a0a4839314ae6146cd09c6d092e6d09316f500a6f502190626a91dc21b5852eb5e014b5e021b6606ad93131da026ada82b3dab00adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4Modes.m22360.check models[6]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 41 0x6f50e1901a6a919d3191dd31b66154dab18a28393163025d63026a63425d74849c74d49c8414b3a1852ea18931a1a92eba025dba606aba626ac282b3c2849cc284b3c294b3cd092ecd393101a92e0294b303425d24549c273a0a4839314ae6146cd09c6d093190626a91dc21b484b3b5e021d93131da025ddab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4Modes.m9238.check models[6]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 37 0x484c5d48e7546f08ee6f4a14901ab3915ce1919b31b5ac0ab62c6ab66154da839dda9621dab18a8414b3a1893101a92e0294b303425d24549c273a0a4839314ae6146cd09c6d09316f085d6f500a6f502190626a91dc21b5852eb5e021b6606ad93131da026ada82b3dab00adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4Modes.m60268.check models[6]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 38 0x7ad09c81993181d20a8294b382d49c8866548adc218ae6148d19318d692e8f500a8f60218f606aa6059ca66754a66a6aace0e1ace154ad292eaf606ab18333b18373b18b2eb18d31b1aa0ab1eb2eba626ac83931cab8b1cd092ed002b3d10333d11d31d13d31d5b131d61573d63154d6318a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4Modes.m6889.check models[6]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 53 0x8ae6148d68e58d692e8f50219966eca766ecaf6021b162e5b1ad8bb1e32ab1eb56ba626ac28999c83935c8b956ca9625cab8b1cabd88d00335d13b32d4b172d5b014d614b3d63054d6355615cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d60eca6046ba66750ace0ecb18372ca889eca8999d10335d11ae0d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4Modes.m184036.check models[6]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 56 0xa8a946ad6129af085db12d81b18d31b1ad83b1e353b1eb2eba025dc61583c896c4c896c5ca8cb3cd390dd0025dd01aa6d1039dd10b2ed11ae2d1330dd13d31d5b131d604b3d63171d6318a0f1a220f28c515954615ad2915cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a7942c581954681d40c81e2228816b48d6129aca946b1ad29b1e222cab811d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4Modes.m184036.check models[6]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 55 0x7966e87966ec7a425d88e6ec8d692e95dc219951999966ecace0e1ace956af085daf6021b12d8bb1eb2eba0372ba626acacd99cadd98d002b3d10332d15d98d15d99d1bb72d5b014d6059cd61172d65d990f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68dce07903357951998d1ae08d51998d60eca66750ac889eace0ecb18335b18372ca8999d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4Modes.m65938.check models[6]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 24 56 0x7a43428295838adc21af085daf28c5af606ab12d81b12d83b1ba0ab1cc11b1e213ba6253cd092ecd3931d0026ad002b3d10333d10d31d11ae6d11d81d11d83d13b8ad13d31d63453d64c530f1a220f28c50f4a5a15954615ad2915cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e22254b0b4674a5a67540c7942c581954681d40c81e2228816b48d6129aca946b1e222cab811d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4Modes.m65938.check models[6]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 53 0x8ae6148d62e58d692e8d6ae88d6b2e9962e59966eca1a92ea66b56ad292eaf085db162e5b1ac0bb1e225b1e614c294b3c8b956caba0acd3935d002b3d11d31d1338bd13b32d13d31d5b172d6026ad61172d63d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68dce07903357951998817358d1ae08d5199a66750ac889eace0ecb18372ca8999d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4Modes.m26572.check models[6]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 24 53 0x8ae6148f505a9916c5996129a76614ad6129af085db12d83b18d31b1e129ba6253c61b42ca8cb3cd390dd01aa6d10333d11583d11ae6d13b0ad1ba0ad6046ed63171d631740f1a220f28c515954615cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c79438381954681d40c81e2228816b48d6129aca946b1ad29ca96b4cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4Modes.m26572.check models[6]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 40 0xf2a6a159d311ac69c302a6a303d313a206a42b4b344449c44469c446a6a54c09c54c49c68869c688cb368c69c81e414881931881d3188565d88692e8d11318d19318d6b2ea6065da60a6ab18b2eb18d31ca9cb3cabcb3d10b2ed10d31d13d310f485d15a52e1a92b3675a0a790131ac809ccab614d6006a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4Modes.m13450.check models[6]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 24 55 0x7966e87a026a7a03727a425d8f50218f601495e0219951999966e5ac8971ace0a1af6021b12d8bb1bb56b1e20ac294b3cd0931d13b0ad14d99d15d8bd15d99d1bb70d5b172d6059cd63054d65d880f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254e0ec67046b6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046bace0ecb18335b18372ca889eca8999d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4Modes.m61564.check models[6]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4Modes.m1090,[input0]⟩,⟨doubleK4Modes.m6760,[input1]⟩,⟨doubleK4Modes.m65674,[input2]⟩,⟨doubleK4Modes.m26308,[input3]⟩,⟨doubleK4Modes.m13186,[input4]⟩,⟨doubleK4Modes.m6868,[input5]⟩,⟨doubleK4Modes.m2494,[input6]⟩,⟨doubleK4Modes.m1036,[input7]⟩,⟨doubleK4Modes.m6706,[input8]⟩,⟨doubleK4Modes.m20188,[input9]⟩,⟨doubleK4Modes.m20026,[input10]⟩,⟨doubleK4Modes.m59338,[input11]⟩,⟨doubleK4Modes.m19972,[input12]⟩,⟨doubleK4Modes.m6850,[input13]⟩,⟨doubleK4Modes.m532,[input14]⟩,⟨doubleK4Modes.m184198,[input15]⟩,⟨doubleK4Modes.m66100,[input16]⟩,⟨doubleK4Modes.m61726,[input17]⟩,⟨doubleK4Modes.m22360,[input18]⟩,⟨doubleK4Modes.m9238,[input19]⟩,⟨doubleK4Modes.m60268,[input20]⟩,⟨doubleK4Modes.m6889,[input21]⟩,⟨doubleK4Modes.m184036,[input22]⟩,⟨doubleK4Modes.m184036,[input23]⟩,⟨doubleK4Modes.m65938,[input24]⟩,⟨doubleK4Modes.m65938,[input25]⟩,⟨doubleK4Modes.m26572,[input26]⟩,⟨doubleK4Modes.m26572,[input27]⟩,⟨doubleK4Modes.m13450,[input28]⟩,⟨doubleK4Modes.m61564,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[6]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span1090 : doubleK4Modes.m1090.Span models[6]! 1 2 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span6760 : doubleK4Modes.m6760.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span65674 : doubleK4Modes.m65674.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span26308 : doubleK4Modes.m26308.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span13186 : doubleK4Modes.m13186.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span6868 : doubleK4Modes.m6868.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span2494 : doubleK4Modes.m2494.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span1036 : doubleK4Modes.m1036.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span6706 : doubleK4Modes.m6706.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span20188 : doubleK4Modes.m20188.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span20026 : doubleK4Modes.m20026.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span59338 : doubleK4Modes.m59338.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span19972 : doubleK4Modes.m19972.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span6850 : doubleK4Modes.m6850.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span532 : doubleK4Modes.m532.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span184198 : doubleK4Modes.m184198.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span66100 : doubleK4Modes.m66100.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span61726 : doubleK4Modes.m61726.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span22360 : doubleK4Modes.m22360.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span9238 : doubleK4Modes.m9238.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span60268 : doubleK4Modes.m60268.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span6889 : doubleK4Modes.m6889.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span184036 : doubleK4Modes.m184036.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span65938 : doubleK4Modes.m65938.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span26572 : doubleK4Modes.m26572.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span13450 : doubleK4Modes.m13450.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span61564 : doubleK4Modes.m61564.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.doubleK4Rows3
