module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4 elementary gate -/

namespace Seven.GateBits.doubleK4Rows5

def input0 : Chunk := ⟨0,
      wordBlock 24 60 0x81e32a81e356885c58885ca188666c95dc2195e014a1852ea61b72a6666ca66756a8e6e5ac9b70ac9b72acb956acbb56acbb72ace0a1b1bb56b1e356ba626ac28999c294b3cab98bcacd99cd3931d11b32d12d8bd282b3d64d99d6558b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68cd5068dce07951998817358d1ae08d51998d60ecac889eace0ecb18335b18372ca889eca8999d10335d11ae0d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4Modes.m60052.check models[6]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input1 : Chunk := ⟨1,
      wordBlock 24 58 0x88393188672e95e021996129a6278da64b46a6666aac88b3ac9aa6ac9b42ace151ace154b1ad43b1ba0ab1cc11b1e353ba025dc29583c61b46ca889dcacd81cacd83cd092ed10333d11b31d12d81d142c5d14d81d2ba0ad6046ed6318ad64c530f1a220f28c515954615cc111aa60c1ac3832328c523381123540c302d293a505a42c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c8816b48d6129aca946b1e222ca96b4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4Modes.m60052.check models[6]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 35 0x6f50e1915ce19162eab60573da039dda318a2f3a0a50425d50626a63026a74849c8414b3a18931ba026ac2849c01a92e0294b303425d24549c273a0a4839314ae6146cd09c6d092e6d09316f500a90626a91dc21b484b3b5852eb5e021b6606ad93131da82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4Modes.m2704.check models[6]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0x88692e89e6148adc218add998ae6148f60eca726ecaceb56af085daf6021b00335b0626ab08372b12d8bb162e5b1ac0bb1ba0ab1cb56b1e32acacd99cadd98d10332d11d31d15d98d15d99d2ba0ad494b3d6059cd63154d64d98d64d99d6558b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d5199a62788a66750ac889eace0ecb18335ca8999d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4Modes.m65722.check models[6]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 24 54 0x8d692eae085daf085db082b3b1e353d0026ad002b3d01aa6d11d81d13b8ad13d31d282b3d2ba0ad484b3d484b4d494c4d5052ed5852ed6046ed61d81d631710f1a220f28c515954615ad2915cc111aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca8c5aca946b1ad29b1e222ca96b4cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4Modes.m65722.check models[6]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 60 0x8d6ae88d6b2ea62a6aa66556a704ecae0999af085daf6021af60ecb0e2e5b1ac0bb1e32bb1e614c8b956ca3956cab014cab8b5cabb88d002b3d10d99d11d31d1338bd13d31d18372d2ba0ad494b3d5852ed5b014d60372d60d99d61172d63d88d63d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254e0ec6704ec68cd5068dce07903357951998817358d1ae08d51998d60eca62788a66750ac889eace0ecb18372ca8999d13b88d63172 ++
      wordBlock 24 1 0x8d62e5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4Modes.m26356.check models[6]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input6 : Chunk := ⟨1,
      wordBlock 24 54 0xa726c4a726c5a76614ae085daf085db1a70dca085dcab98dcaba0acabcb3d0026ad002b3d10d31d11ae6d13b8ad19b46d29aa6d484b3d514c4d5b014d6085dd61181d63171d63c530f1a220f28c50f4a5a15954615cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e22254b0b4674a5a67540c7942c581954681e2228816b48d6129aca8c5aca946b1ad29b1e222cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4Modes.m26356.check models[6]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 36 0x2324ee42c99d819373159d311ac09c302a6a3a206a3a226a42b41444469c54bcb354c09c54c49c67565d68d69c81d82188193188565d88585d8d19318d692ea6065da66a6aca9cb3d10b2ed10d31d13d310f485d15a52e1a92b3675a0a790131ac809cb1ec21cab614d6006a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4Modes.m13234.check models[6]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 60 0x6b5c2188692e8add998ae6148d692e8f60ec9966eca4052ea726ecace0e1ace956af085daf6021b0626ab12d8bb1ac0bb1eb50ba6750c294b3c80931c83931ca3956d002b3d13b32d18372d282b3d4b172d5b014d5b172d61172d63054d6358b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68dce07903357951998817358d1ae08d5199a6046ba62788a66750ace0ecb18372ca8999d10335d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4Modes.m6916.check models[6]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 24 57 0x8ae6149916c5a726c4ad6129af085daf28c5b0626ab12d81b18d31b1ad43b1e213ba025dba6253c896b4c896c5ca085dca9d81cab98dd0026ad002b3d10333d13b8ad19b42d484b3d49546d4b0b4d51583d5852ed5b1310f1a220f28c515954615cc111a96b41aa60c2328c5233811302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c581954681d40c81e2228816b48d6129aca8c5aca946b1e222cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4Modes.m6916.check models[6]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0x9966e59966e8a404b3a4052ea766e5a766ecace09cace0e1ae0999af085daf6014af6021b0025db002b3b0626ab12d8bb162e5b1e225ba0372ba6750c294b3c63b70c8092ec80931c83931c8b956ca1770cab816cab8b1d0025dd11b32d11b98d13ae0d13b0ad2ba0ad5b00ad5b014d63054d6306ad631540f1ae015cd501aa788302c6b3a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e7903357951998817358d5199a62788ace0ecb18372 ++
      wordBlock 24 6 0x8867288add998ae6148d518a8f60218f606a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4Modes.m2542.check models[6]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨1,
      wordBlock 24 60 0xace151ad292eae2981af6011af6014b002b3b082b3b1e213b1e32ab1e353ba025dba6253c61b42ca085dcab8a6cab8b1d0025dd002b3d01aa6d1039dd11ac2d11ae6d13b8ad29aa6d484b3d5052ed5852ed5b014d6046ed6306ad631510f1a220f4a5a15ad2915cc111a96b41aa60c2328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca946b1ad29b1e222cab811 ++
      wordBlock 24 4 0x8ae614996129a7260ca726c4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4Modes.m2542.check models[6]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 58 0x88672e8add998ae6148f60148f60ec9966e5a4052ea766e5ace156ae0999af085daf6014af6021b002b3b00335b162e5b1e356c294b3c83931c896e5ca3956cab98bd0026ad13b8bd1bb56d282b3d484ecd5852ed5b00ad6059cd61570d631540f1ae015cd501aa788302c6b3a31723a5199444a9e54b17254cd5067046b6704ec68889e68cd5068dce07951998817358d5199a6046ba62788a66750ace0ecb18372ca8999d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4Modes.m1084.check models[6]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 55 0x8adc218ae6148d612e996129af28c5af6014b0626ab12d81b1ad0db1e32eba025dba6253c896b4c896c5ca085dca96a6d002b3d10333d13b31d29aa6d494c4d49546d5b00ad6046ed63054d631710f1a220f28c515954615cc111a96b41aa60c2328c5233811302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c8816b48d6129aca8c5aca946b1e222ca96b4cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4Modes.m1084.check models[6]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 51 0x21b93122d49c31dc213931313ab00a3ab0143ad00a41b93143425d43626a473a0a55b01455e01455e02156606a64052e64549c68085d7a026a7a425d7a82b37ad00a7ad09c8294b382d49c83626a8adc218cd09c8f500a8f50218f60218f606aa4052ea76614ad092ead0931af085daf6021af606ab002b3b0626ac8092ec83931d002b3d1ba0ad4849cd484b3d494b3d5852ed5b014d5b131⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4Modes.m6754.check models[6]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 24 37 0x38509c54606a78d09c8c606aae606ad5313120292e20393120549c3b30143b500a40393140425d40626a56b01456e02164849c64d49c6909317b025d7b026a7b425d8014b380549c80626a8dd0218de0148de021a484b3ad8931ada92eb2026ab2626ac93931d2025dd6849cd694b3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4Modes.m65668.check models[6]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 34 0x78d09cae606ad5313120393120549c3b300a3b301440393140626a56e02164849c64d49c7b026a7b425d7b50218014b380549c80626a8dd00a8de021a484b3ad8931ada92eade014b2025db2026ab2626ac9092ec90931c93931d2025dd6849cd6b00ad6b014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4Modes.m2488.check models[6]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 24 39 0xd23b8ad6b18a8c606aae606a0da92e1694b31b425d20393120549c3b30143b500a40393140425d40626a56b00a56b01456e02164d49c6909317b026a7b502180549c80626a8dd00a8de021a484b3ad8931ada92eade014ade021b2025db2026ab2626ac9092ec90931c93931d2026ad6849cd6b014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4Modes.m6700.check models[6]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 36 0x48e6d448e7546f08ee6f50e16f6021915ce19162eab4e0a1b60573b66154da0373da425dda839ddab18a28292e2f30148414b301a92e0294b303425d24549c273a0a4839314ae6146d092e6d09316f500a6f502191dc21b4849cb5852eb5e021b6606ada82b3dab00adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4Modes.m59548.check models[6]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 24 36 0x48e7546f08ee6f50e1915ce1b60573b66154da839ddab18a28292e50425d63026a8414b395d00aa1852ec2849c01a92e0294b303425d24549c273a0a4839314ae6146cd09c6d092e6d09316f085d6f500a91dc21b4849cb484b3b6606ad93131da025dda026ada82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4Modes.m20182.check models[6]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 44 0x263b4a263b8a48e6d448e7546f08ee6f50e1915ce1915da1b60573b66054b66154da0373da3154da839ddab18adab2b328292e2f301463425d8414b3a1852ea18931c282b3c2849cc294b3cd092e01a92e24549c273a0a4839314ae6146d092e6f500a6f502190626a91dc21b4849cb484b3b5e014b5e021da025dda026adab00adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4Modes.m7060.check models[6]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 24 56 0x7966e87a03727a425d8294b38f500a8f60148f606a95e0219951999966e5ace0acace0e1af085daf6014b12d8bb162e5b1bb56b1e32acab8b1d0025dd11b32d5852ed5b172d6046cd6055ed62d8bd64d9915cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca62788a66750ace0ecb18335b18372ca8999d11ae0d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4Modes.m59386.check models[6]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨1,
      wordBlock 24 58 0x68cd5368dce17a42537ad09c82d4a68839318d51a18f606a95e021a64b42a7260cace154af28c5b12d81b18373b1e362ba6253d002b3d01aa6d10333d11ae6d11b06d13b8ad5b131d6046ed61573d61574d63174d631910f28c50f4a5a15954615ad2915cc111a96b41aa60c1ac38323381123540c302d2942b81142c38342e222444a5a54b0b467540c7942c579438381954681d40c81e2228816b48d6129aca946b1ad29b1e222cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4Modes.m59386.check models[6]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 24 55 0x82d58b8866ac8add998d1b329966e59966eca60999ace154af085db12d8bb162e5b1ac0bb1e32ab1e614c28999c896e5cab831cab8b5caba0ad0025dd002b3d1052ed13b32d6046cd6055ed6059cd605abd639560f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68dce07903357951998d1ae08d51998d60eca6046ba62788a66750ace0ecca8999d10335d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4Modes.m20020.check models[6]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨1,
      wordBlock 24 56 0x7ad09c81e35382d4a688626a8d1ae68f606a996129a66754ad0931af6011b1a60cb1a70db1e32ab1e353b1e362ba606aba6253c61b46ca9aa6cab98dd01aa6d10333d1039dd1052ed11ae2d5b131d6046ed6314a0f1a220f28c515954615ad2915cc111a96b41ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381d40c81e2228816b4aca946b1e222ca96b4d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4Modes.m20020.check models[6]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 58 0x8294b38add998d68e58d692e8f606a9966e5a726ecaf085daf6021b12d8bb162e5b1ac0bb1e32aba025dba0372c294b3cab831cab8b1cab8b5cd3b88d0025dd002b3d13b32d13b90d494b3d5b00ad5b014d60d99d61172d63054d63556d63d70d63d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68cd5068dce07903357951998817358d1ae08d5199a6046ba66750ace0ecb18372ca8999d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4Modes.m6898.check models[6]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨1,
      wordBlock 24 58 0x81e35382d4a68adc218d1ae68f606aa66754ace154af085db18d31b1ad43b1e353b1eb2eba026aba606aba6253cab98dd01aa6d10333d1039ad11b06d11d31d1330dd13d31d5852ed61473d6314ad63174d63191d634530f1a220f28c515cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a7942c581954681d40c81e2228816b48d6129aca946b1ad29b1e222ca96b4d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4Modes.m6898.check models[6]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 40 0x48e6d448e7546d50e16f50e1915ce1915da19162eab5e154b66154da318ada839ddab18a2f502150425d5ae0217484b38414b395d00aa1a92e01a92e0294b303425d24549c273a0a4839314ae6146cd09c6d092e6d09316f085d6f500a90626a91dc21b4849cb484b3b5852eb6606ad93131da82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4Modes.m580.check models[6]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 59 0x81d55e81e32a885ca188665488666c95e01495e0219966e59966eca18372a66654a6666cac88b1ac9b72acbb72ace0a1b1bb56b1e32aba626aba6750c28999c294b3cab8b1cadd8bcd092ecd3931cd3b88d11b32d13b0ad6046cd65d980f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d51998d60eca62788ac889eace0ecb18335ca889ed10335d11ae0d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4Modes.m59332.check models[6]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 60 0x7951a181e3538839318d61a1a1a90da61583a64b46a66654a66754a8a946aca8eeace0d4ace162b18333b18373b1e353ba025dba026ac294a6c61583ca899dca9634cadc21cd390dd10333d1039dd11ae2d12d83d13b0ad13b8ad6046ed615740f1a220f28c515954615cc111aa60c1ac3832328c523381123540c302d293a505a42b81142e222444a5a54b0b4674a5a7942c581954681e2228816b48d6129aca8c5aca946b1ad29b1e222ca96b4cab811d61583 ++
      wordBlock 24 1 0x79439d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4Modes.m59332.check models[6]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4Modes.m60052,[input0]⟩,⟨doubleK4Modes.m60052,[input1]⟩,⟨doubleK4Modes.m2704,[input2]⟩,⟨doubleK4Modes.m65722,[input3]⟩,⟨doubleK4Modes.m65722,[input4]⟩,⟨doubleK4Modes.m26356,[input5]⟩,⟨doubleK4Modes.m26356,[input6]⟩,⟨doubleK4Modes.m13234,[input7]⟩,⟨doubleK4Modes.m6916,[input8]⟩,⟨doubleK4Modes.m6916,[input9]⟩,⟨doubleK4Modes.m2542,[input10]⟩,⟨doubleK4Modes.m2542,[input11]⟩,⟨doubleK4Modes.m1084,[input12]⟩,⟨doubleK4Modes.m1084,[input13]⟩,⟨doubleK4Modes.m6754,[input14]⟩,⟨doubleK4Modes.m65668,[input15]⟩,⟨doubleK4Modes.m2488,[input16]⟩,⟨doubleK4Modes.m6700,[input17]⟩,⟨doubleK4Modes.m59548,[input18]⟩,⟨doubleK4Modes.m20182,[input19]⟩,⟨doubleK4Modes.m7060,[input20]⟩,⟨doubleK4Modes.m59386,[input21]⟩,⟨doubleK4Modes.m59386,[input22]⟩,⟨doubleK4Modes.m20020,[input23]⟩,⟨doubleK4Modes.m20020,[input24]⟩,⟨doubleK4Modes.m6898,[input25]⟩,⟨doubleK4Modes.m6898,[input26]⟩,⟨doubleK4Modes.m580,[input27]⟩,⟨doubleK4Modes.m59332,[input28]⟩,⟨doubleK4Modes.m59332,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[6]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span60052 : doubleK4Modes.m60052.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input0 verified0).append (ModeRow.Span.leaf input1 verified1))

theorem span2704 : doubleK4Modes.m2704.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span65722 : doubleK4Modes.m65722.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span26356 : doubleK4Modes.m26356.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input5 verified5).append (ModeRow.Span.leaf input6 verified6))

theorem span13234 : doubleK4Modes.m13234.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span6916 : doubleK4Modes.m6916.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span2542 : doubleK4Modes.m2542.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input10 verified10).append (ModeRow.Span.leaf input11 verified11))

theorem span1084 : doubleK4Modes.m1084.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span6754 : doubleK4Modes.m6754.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span65668 : doubleK4Modes.m65668.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span2488 : doubleK4Modes.m2488.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span6700 : doubleK4Modes.m6700.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span59548 : doubleK4Modes.m59548.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span20182 : doubleK4Modes.m20182.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span7060 : doubleK4Modes.m7060.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span59386 : doubleK4Modes.m59386.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input21 verified21).append (ModeRow.Span.leaf input22 verified22))

theorem span20020 : doubleK4Modes.m20020.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input23 verified23).append (ModeRow.Span.leaf input24 verified24))

theorem span6898 : doubleK4Modes.m6898.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input25 verified25).append (ModeRow.Span.leaf input26 verified26))

theorem span580 : doubleK4Modes.m580.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span59332 : doubleK4Modes.m59332.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.doubleK4Rows5
