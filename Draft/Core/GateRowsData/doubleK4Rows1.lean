module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix021111
public import Draft.Core.GateRowsData.Suffix02112
public import Draft.Core.GateRowsData.Suffix02121
public import Draft.Core.GateRowsData.Suffix0222
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.doubleK4Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4 elementary gate -/

namespace Seven.GateBits.doubleK4Rows1

def input0 : Chunk := ⟨0,
      wordBlock 24 23 0x6ac981a724c4d193423a375444365454eca154ece1675a0a68c89d68c8c17901318193338d5b0a8d5b8aa62544ac809cb1ec21cab614d11333d11382d6006a2324c442c981⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4Modes.m13290.check models[6]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix0222.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 24 45 0x3a318a443b0a444a564466a554b0b154b15454ccc154e15467545c68889d68ccc168dce179438279518a81953381954481d50b8816a5885ca1885d0b8866548d1b828d50e18d60e18d612aa6045ca62744a66754ac88b1aca8c1ace0e1ace154b1832ab18333b1ad0bb1e32aca889dca88b1cab8b1d10333d11b82d6046ed61544d63054d6318a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4Modes.m9024.check models[6]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 24 25 0xb1ad0bca96a5d13b8ad61544d6318a0f48c115a5441a938223246e305b0a3a36543a375442c89d44365454eca154ece179012a819333886c538d5b0a8d5b8aa6246eac809ccab614d11333⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4Modes.m13236.check models[6]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 24 24 0x273a0a4ae6146f086e6f4a566f50216f505c6f50e190626a91dc2191dd0bb4849cb5e021b5e12ab66154d9032ad90333da96a5dab014dab18a02a9810314c42726c44acd81919b42⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4Modes.m7062.check models[6]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix02121.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 24 40 0x3a318a443b0a54b15454ccc154e15467046e674a5667545c68889d68ccc168dca168dce179032a7943827950e179510a79518a81953381d50b8816a5885ca18866548d1b828d510a8d60e1a6046ea62744a66654a66754ac889daca8c1ace154b18333b1ad0bca889dca96a5d10333d13b8ad6045cd61544⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4Modes.m6900.check models[6]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 24 42 0x2328c13a31543a518a42c382443b0a444a5654b0b154b15454ccc154e15467045c674a5668ccc168dca168dce17903337950e179510a81954481e32a8816a5885ca1885d0b8866548d1b828d510a8d518aa6046ea66754ac889dace0e1b18333b1ad0bb1e32aca88b1cab8b1d10333d13b0ad13b8ad6046ed61544d6318a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4Modes.m6846.check models[6]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix021111.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 24 49 0x48465d48e6d46f585d901cb3919c2191eb2eb58d31b5a00ada3014da869cda9021dab2b328292e2f30142f3a0a2f502150425d5ab0145ae61463026a63085d8414b395dc21a1852ea1a92ec282b3c2849cc294b301a92e0294b303425d24549c273a0a4839314ae6146cd09c6d09316f085d6f502190626a91dc21b4849cb484b3b5852eb5e014b6606ada025dda82b3dab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4Modes.m184204.check models[6]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 24 44 0x6f425d901cb3919d3191eb2eb5a92eb5e52eb6025db6206ada065dda085dda94b3dab20adab2b328292e5ab0145ae02163025d63026a7484b38414b395e014a1852ea1892eba025dc2849cc284b3cd092e01a92e0294b303425d24549c273a0a4839314ae6146f085d6f500a90626a91dc21b4849cb484b3b5e021da025dda026adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4Modes.m26740.check models[6]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 24 37 0x24292e48425d4accb36f425d6f4a0a9014b3919b2eb5a92eda94b328292e2f301450425d7484b38414b3ba626acd092ecd39310294b303425d24549c273a0a4839314ae6146cd09c6d092e6f085d6f502190626a91dc21b484b3b5852eb5e014b5e021da025dda82b3dab00adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4Modes.m22366.check models[6]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 24 43 0x24272e243ab3484c5d48672e6cca9c6f4a14901ab3905c5db494b3b5ac0ab5e12eb62c6ad91731da425dda962128292e50425d63026aa18931ba025dc2849ccd092e01a92e0294b303425d24549c273a0a4839314ae6146d092e6f085d6f500a6f502190626a91dc21b484b3b5852eb5e021b6606ada025dda82b3dab00adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4Modes.m60274.check models[6]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 24 37 0x48672e6f505d901ab3905c5db5e12edab0b328292e2f3a0a5ae61463085d8414b395dc21a1852eba626ac282b3c2849c01a92e0294b303425d24549c273a0a4839314ae6146d092e6d09316f085d6f502190626a91dc21b484b3b5852eb5e014b5e021da025dda82b3dab00adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4Modes.m20908.check models[6]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 24 39 0x48465d48672e6f505d6f585d901cb391eb2eb5ac0ada9621dab2b328292e2f301463026a8414b395d021a1852ea1892eba025dba626ac2849c01a92e0294b303425d24549c273a0a4ae6146d09316f085d6f500a6f502191dc21b484b3b5852eb5e014b5e021da025dda026ada82b3dab00adab014⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4Modes.m7786.check models[6]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 24 57 0x8f606a995199a726ecad0999ad60ecaf6014b162e5b1aa0ab1eb2eb1eb56ba025dba606ac28999c8b956ca892ecabcb3cabd8bcd3131d002b3d103abd13b90d5852ed5b00ad5b131d614b3d61d70d6300ad635560f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68dce07903358817358d1ae08d51998d60eca6046ba66750ac889eace0ecb18372ca8999d10335d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4Modes.m184042.check models[6]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 24 59 0x81d90d8294a682d4a68d19318d590d8f606aa60a6aa62a6aa66453ac8931ace0d4ad290daf606ab0626ab18d31ba6253c61583cd0931d0026ad01aa6d1026ad11b06d11b46d1330dd5b131d6049cd63191d63c530f1a220f28c50f4a5a15954615cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e22254b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca8c5b1ad29b1e222ca96b4d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4Modes.m184042.check models[6]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 24 57 0x8d68e58d6b2e9966e59966eca66b56aceb56b162e5b1852eb1e22ab1eb56ba626bc294b3c63b88c89770ca97a0cab831cabb88cabd8bcd092ed0025dd13d31d5b172d60372d61770d63556d63d8b0f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba62788a66750ac889eace0ecb18372ca8999d11ae0d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4Modes.m26578.check models[6]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 24 57 0xa7260cad0931af606ab1e129b1e614ba606aba6253ca9a22ca9c21cd3131d002b3d01aa6d10d29d10d31d114c4d11b06d11d31d13131d13d31d19a22d1ba0ad494a6d61181d6314ad63c530f1a220f28c50f4a5a15954615ad2915cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228816b48d6129aca946b1ad29b1e222cab811⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4Modes.m26578.check models[6]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 24 60 0x88665d8d558b8f60149966e5af6021af606ab12d8bb162e5b1ad48b1e20ab1e614c282b3c28999c294b3c8b956ca9614cab831cabb88cd3b88d0025dd0026bd002b3d102f5d13af0d5852ed605abd6146bd61556d63072d639560f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca66750ac889eace0ecb18335b18372ca8999d10335d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4Modes.m22204.check models[6]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 24 54 0x88606aa60453a7260cace09cace0d4ad0931af6014b1830db1ac29ba626ac896c5ca969ccaba0acd390dd01aa6d1030dd11583d13131d13b2ed19a22d494a6d5852ed60453d6306ad6314ad631910f1a220f4a5a15954615cc111a96b41aa60c2328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c79438381954681d40c81e2228816b48d6129aca946b1ad29b1e222cab811⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4Modes.m22204.check models[6]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 24 57 0x7966e57966e87a026b7a425d8f606a95d00a9951999966e0aca8e8accb56b1e22ab1e356c896e5cab98bd002b3d1bb56d5852ed5b172d60598d61570d62c6bd62d8bd64d98d64d99d65d8bd65d990f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca6046ba62788ac889eace0ecb18372ca8999d10335d11ae0d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4Modes.m60112.check models[6]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 24 55 0x7a425381893182d4a6885d0d88666a95e0219916c5a1a90da6266aa7260cace0d4ad290daf6021b12d83b1ac29b1ba0ab1cc11caa60cd0025dd01aa6d11b31d14d83d1ba0ad494a6d630530f1a220f28c515ad2915cc111a96b41aa60c2328c523381123540c302d293a505a42b81142e222444a5a54b0b4674a5a67540c7942c581954681d40c81e2228816b48d6129aca8c5b1ad29b1e222ca96b4cab811d61546d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4Modes.m60112.check models[6]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 24 55 0x8ae6148f606a9966e5a704ecb162e5b1ac0ab1ad48b1e32eb1e614ba025dba6750c28999c294b3cab8b3cabb88cd092ecd3b88d002b3d102ecd13b31d1bb72d60599d605abd6085dd615700f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec6704ec68889e68cd5068dce07903357951998817358d1ae08d51998d60eca62788a66750ac889eace0ecb18335b18372ca8999d13b88d63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4Modes.m20746.check models[6]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 24 57 0x88606a8862538adc21a6666aa76614ad290dad6129af28c5af6021af606ab12d83b1ac29b1e614ba606aba6253ca9634caba0ad0026ad01aa6d11583d116c5d11b06d13131d1ba0ad494a6d6085dd63053d6314ad631910f1a220f4a5a15cc111a96b41aa60c2328c523381123540c302d293a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c81e2228d6129aca8c5b1ad29b1e222ca96b4cab811⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4Modes.m20746.check models[6]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 24 58 0x8d6b2e8f500a9917359966e09966e59966eca766ecb162e5b1e356b1eb56ba606aca9cb3cab8b3cabcb3cabd8bcd092ed002b3d13b31d13d88d1bb72d5b131d60d99d61172d61570d63072d63d500f1ae015cd501aa788302c6b3a27883a31723a5199444a9e54b17254cd5054e0ec67046b6704ec68889e68dce07903357951998817358d1ae08d51998d60eca62788a66750ace0ecb18335b18372ca8999d10335d11ae0d13b88d6046bd63172⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4Modes.m7624.check models[6]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 24 55 0x82958382d4a68adc218ae6148f60218f606aa6666aa7260cace0d4ad290dad6129b18d29b1ac0ab1ac29b1ea22ba626ac896c5ca9634ca98a6d01aa6d11b06d11b31d11d83d1330dd13d31d6314ad631910f1a220f28c515954615cc111aa60c1ac3832328c523381123540c3a505a42b81142c38342e222444a5a54b0b4674a5a67540c7942c579438381954681d40c8816b48d6129aca946b1ad29b1e222cab811d61583⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4Modes.m7624.check models[6]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 24 47 0x919b46919b72b62d83d916e524272e243ab3484c5d48672e901ab3905c5d91e22ab5e12eb62c6ab661a1d91731d930d42f500a5ae02163425d7484b38414b384549c95d00aba025dc2849ccd092e01a92e0294b303425d24549c273a0a4ae6146cd09c6d092e6d09316f085d6f502190626a91dc21b4849cb5852eb5e014b6606ad93131da025dda026ada82b3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4Modes.m1306.check models[6]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 24 54 0x42b4b367465d79052e79092e81e52e81e92e881cb3b1ab2eb1eb2ecabcb3d6025dd6085d0d292e1494b31a425d21a92e21b93122d49c31dc213ab00a3ab0143ad00a41b93143425d43626a473a0a55b00a55e01456606a64049c6404b36adc217a026a7a425d7a82b37ad00a8294b382d49c83626a8ae6148f500a8f50218f6021a4049ca404b3a76614ad0931ad292eaf085db0025dc8092ed0025dd1ba0ad4849c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4Modes.m26416.check models[6]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 24 60 0x2328c542c3836704ec819546b18372b1ad29ca89993a505d44672e54b0b388672e8d612e75dc21ba82b3c3085dcf085d0d292e1494b31a425d21a92e31ba0a31dc213ad09c41b931473a0a56606a68085d68092e6809316adc217a026a7a425d7a82b37ad00a8294b383626a8adc218ae6148cd09c8f500a8f6014a4049ca404b3a4052ea76614ad292eaf085db0025db0626ac8092ec83931d0025dd0026ad002b3d1ba0ad4849cd494b3d5852ed5b014d5b131⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4Modes.m1144.check models[6]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 24 41 0x67565d688cb36b085d6b5c2174849c7484b374d09c7882b37951a181982181d20a81d82181e41484549c881cb388585d89e6148d60d48d692e8d6b2ea5852ea6065da62a6aace0d4ae085db1822ab18b2eb1ab2eb1eb2eba025dba606ac282b3c2849cc294b3ca869cca8831ca9c21cabcb3d13d31d2ba0ad6314a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4Modes.m6841.check models[6]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0x95dc219966eca18372a5852eac8b72aca92eaceae0b1aa0ab1e26bb1eb56ba025dba606ac2849ec284b3c28999c294b3ca9c21cabcb3cd092ecd3131d1025dd103abd13b90d13d31d2ba0ad614b3d63556d6358bd63d50d63d8b0f1ae015cd501aa788302c6b3a31723a5199444a9e54b17254e0ec67046b6704ec68889e68cd5068dce07903357951998817358d51998d60eca6046ba62788a66750ac889eace0ecb18335b18372ca8999d11ae0d13b88d63172 ++
      wordBlock 24 2 0x81e55681e821⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4Modes.m183988.check models[6]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 24 60 0x88570d88590d88692e8c1aa68d51a18d61918d61a195d00ca6049ca62645a626c5a66614ac8931aca90dace0d4ace162aceaa6b18d31b1e26aba026aba606ac2849cca869cca98a6cd3931d1026ad11b06d11b46d1330dd13a0ad282b3d29aa6d51583d634530f1a220f28c515954615ad2915cc111a96b41aa60c1ac3832328c523381123540c302d293a505a42b81142c38342e22254b0b4674a5a67540c7942c581e2228d6129aca946b1e222ca96b4d61583 ++
      wordBlock 24 4 0x7951a179530d81e52e881d31⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4Modes.m183988.check models[6]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨doubleK4Modes.m13290,[input0]⟩,⟨doubleK4Modes.m9024,[input1]⟩,⟨doubleK4Modes.m13236,[input2]⟩,⟨doubleK4Modes.m7062,[input3]⟩,⟨doubleK4Modes.m6900,[input4]⟩,⟨doubleK4Modes.m6846,[input5]⟩,⟨doubleK4Modes.m184204,[input6]⟩,⟨doubleK4Modes.m26740,[input7]⟩,⟨doubleK4Modes.m22366,[input8]⟩,⟨doubleK4Modes.m60274,[input9]⟩,⟨doubleK4Modes.m20908,[input10]⟩,⟨doubleK4Modes.m7786,[input11]⟩,⟨doubleK4Modes.m184042,[input12]⟩,⟨doubleK4Modes.m184042,[input13]⟩,⟨doubleK4Modes.m26578,[input14]⟩,⟨doubleK4Modes.m26578,[input15]⟩,⟨doubleK4Modes.m22204,[input16]⟩,⟨doubleK4Modes.m22204,[input17]⟩,⟨doubleK4Modes.m60112,[input18]⟩,⟨doubleK4Modes.m60112,[input19]⟩,⟨doubleK4Modes.m20746,[input20]⟩,⟨doubleK4Modes.m20746,[input21]⟩,⟨doubleK4Modes.m7624,[input22]⟩,⟨doubleK4Modes.m7624,[input23]⟩,⟨doubleK4Modes.m1306,[input24]⟩,⟨doubleK4Modes.m26416,[input25]⟩,⟨doubleK4Modes.m1144,[input26]⟩,⟨doubleK4Modes.m6841,[input27]⟩,⟨doubleK4Modes.m183988,[input28]⟩,⟨doubleK4Modes.m183988,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[6]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span13290 : doubleK4Modes.m13290.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span9024 : doubleK4Modes.m9024.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13236 : doubleK4Modes.m13236.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span7062 : doubleK4Modes.m7062.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span6900 : doubleK4Modes.m6900.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span6846 : doubleK4Modes.m6846.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span184204 : doubleK4Modes.m184204.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span26740 : doubleK4Modes.m26740.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span22366 : doubleK4Modes.m22366.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span60274 : doubleK4Modes.m60274.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span20908 : doubleK4Modes.m20908.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span7786 : doubleK4Modes.m7786.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span184042 : doubleK4Modes.m184042.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span26578 : doubleK4Modes.m26578.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span22204 : doubleK4Modes.m22204.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span60112 : doubleK4Modes.m60112.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span20746 : doubleK4Modes.m20746.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span7624 : doubleK4Modes.m7624.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span1306 : doubleK4Modes.m1306.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span26416 : doubleK4Modes.m26416.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span1144 : doubleK4Modes.m1144.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span6841 : doubleK4Modes.m6841.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span183988 : doubleK4Modes.m183988.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.doubleK4Rows1
