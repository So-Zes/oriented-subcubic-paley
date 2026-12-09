module

public import Draft.Core.GateRowsData.doubleK4Modes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the doubleK4 elementary gate -/

namespace Seven.GateBits.doubleK4Rows0

def input0 : Chunk := ⟨0,
      wordBlock 24 39 0x911bb0b62d68b6616ada97b0dab1b101952602c29303284d245526263b5626558b27264d273a4a27544b48384d48b95648e6e54ab8964acc934ae6946cca966ccb566d51216f504a905c4b906293915d8b9162e5919b2691dd2191e325b4e094b5e121b62c4bb62d8bd916e5d91725da304adab094⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : doubleK4Modes.m7794.check models[6]! input0 = true := by decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 24 53 0xace16acab9b1d102ddd103b3d13bb0d61566d615b3d631b10f284d1595261ac29323284d23384d23544b302c4b303a4a303a96305c4b305d213a264d3a304a3a504a42b89642c29342e293443a4a443a96444a9644669444672554b09454cc9354e09467544b68cc9379512181952681d52681e325881725885c4b885d218866948867258d1b268d51218d6121a6264dace094b1e325cab896d11b26d6304a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : doubleK4Modes.m7632.check models[6]! input1 = true := by decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 24 38 0xf48dd15a52e15a56e1a92b31a93b33a37b054ed68675ad87900dc7901b18d5ad8ac80dcac816ab1ed68cab7b0d6016ad601b123244b305a4a305b263a364d42c89644364d44369454ec93675a4a68c89668c956819325886c93886d218d5b26a6244ba6258bb1ed21cab694d112e5d11325⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : doubleK4Modes.m13410.check models[6]! input2 = true := by decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 24 60 0x8d50dcaca96eace16ab1ad68b1e36aca89b1ca97b0cab9b1d102ddd103b3d11bb0d13bb0d61566d615b3d631b10f284d1595261ac29323284d23384d23544b302c4b303a4a303a96305c4b305d213a264d3a304a3a504a42b89642c29342e293443a4a443a96444a9644669444672554b09454cc9354e09467544b68cc9379512181952681d52681e325881725885c4b885d218866948867258d1b268d51218d6121a6264dace094b1e325cab896d11b26d6304a ++
      wordBlock 24 1 0x8d1bb0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : doubleK4Modes.m9036.check models[6]! input3 = true := by decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 24 60 0xaca96eace16ab1ad68b1e36aca89b1ca97b0cab9b1d102ddd103b3d13bb0d6056ed605b3d61566d615b3d631b10f284d1595261ac29323284d23384d23544b302c4b303a4a303a96305c4b305d213a264d3a304a3a504a42b89642c29342e293443a4a443a96444a9644669444672554b09454cc9354e09467544b68cc9379512181952681d52681e325881725885c4b885d218866948867258d1b268d51218d6121a6264dace094b1e325cab896d11b26d6304a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : doubleK4Modes.m7578.check models[6]! input4 = true := by decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 24 35 0x15a52e1a92b31a93b33a37b054ed687900dc7901b18d5ad8ac80dcac816ab1ed68cab7b0d6016ad601b123244b305a4a305b263a364d42c89644364d44369454ec93675a4a68c89668c956819325886c93886d218d5b26a6244ba6258bb1ed21cab694d112e5d11325⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : doubleK4Modes.m13248.check models[6]! input5 = true := by decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 24 20 0xa4a56ead816ab26c53b26d93c937b0d21273d213b3d681b10dc95616a58b1b12e520244b325a4a3b364d40489644b69456ec93801325896d218ddb26⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : doubleK4Modes.m13194.check models[6]! input6 = true := by decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 24 38 0x6ccb426ccb566cd09c915d8b919b42b62d81b62d8bb6606ad916c4d916e5d9313101934201c95602a58b02c9810312e50324c426258b2724c448c9564ac9816c809c6cc9566d01316d49816f006a9112e5919342b4809cb4a4c4b58131b6006ab6258bd90131d912e5da006ada1342da809c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : doubleK4Modes.m13620.check models[6]! input7 = true := by decide +kernel

def input8 : Chunk := ⟨0,
      wordBlock 24 56 0x6f08e5919b66b60556b6058bb66556da838bda869cdab38b0716e50aad8b11cb56283931362d81362d8b4ccb424ccb5650626a63026a74849c84549c9916c49916e59966e5a18931ba026aba626ac2849ccd0931cd393101c34202a9810314c424549c263b5626558b2726c448393148b95648e6e54acd816ccb426ccb566cd09c6d093190626a915d8b9162e5919b42b4849cb62d81b62d8bb6606ad916c4d916e5d93131da026a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : doubleK4Modes.m9246.check models[6]! input8 = true := by decide +kernel

def input9 : Chunk := ⟨0,
      wordBlock 24 42 0x726c40acd81119b42714d81715d8b84549c9962e59966e5a8a6c4a8e6e5ba626ac2849cc61b42c63b56cd393101c34202a9810314c424549c263b5626558b2726c448393148b95648e6e54acd816ccb426ccb566cd09c6d093190626a915d8b9162e5919b42b4849cb62d81b62d8bb6606ad916c4d916e5d93131da026a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : doubleK4Modes.m7788.check models[6]! input9 = true := by decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 24 60 0x68d69c68d6e568d8e57946c479538b7956e581993181e55681e956881931881d3188569c8d10c48d11318d11818d18e58d19318d19818d58e58d68e5a60a6aa62b42a66556a66a6aa66b56aca0c4aca142acab42ace8e5ace956aceb56b18d31b1a342b1ab42b1eb56ca869cca9981ca9d81cabd8bd10d31d11d31d11d81d1338bd13d31d13d8bd61142d61181d61d81d63556d6358bd63d8b2324c442c98168c956790131819342a6258bac809cd112e5d6006a ++
      wordBlock 24 6 0x54c4c4670a6a6746c468869c68c69c68c6c4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : doubleK4Modes.m13458.check models[6]! input10 = true := by decide +kernel

def input11 : Chunk := ⟨0,
      wordBlock 24 60 0x54cd5354e0e154e1546704ee674a586754e66888ee68cc9868ccc168cd5368dc9868dce179039d79438279439d7950e179518a81954481957381e3538816b0881730885c58885c988866688867288d1ae68d1b308d1b828d50e18d518a8d60e1a60573a62668a62744a6278da66668a66754ac88eeaca8c1aca8eeace0e1ace154b18373b1ad28b1e353ca899dca96b0cab98dd1039dd11ae6d11b30d11b82d13b30d13b8ad60573d61544d61573d63154d6318a ++
      wordBlock 24 2 0x44672854b154⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : doubleK4Modes.m9084.check models[6]! input11 = true := by decide +kernel

def input12 : Chunk := ⟨1,
      wordBlock 24 60 0x54e0a154e0ea67045c674a16674ac267540b67542667545c6888b168897168cd4168dca17902ea79032a7942c279510a79519c81942681d40b81d42681e21381e22581e32a885ca18866548d1ac28d510a8d519c8d60ea8d612aa6045ca6059ca62784a66654ac88b1ac8971aca941ace0a1ace0eab1832ab1ac0bb1ad41b1e213b1e225b1e32aca88b1ca9625ca9784cab80dcab816cab8b1d102ead1032ad11ac2d13b0ad6045cd6059cd61584d63054d63171 ++
      wordBlock 24 6 0x23540b42c21342e22554b0b154b17154cd41⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : doubleK4Modes.m9084.check models[6]! input12 = true := by decide +kernel

def input13 : Chunk := ⟨0,
      wordBlock 24 60 0x54cd5354e0e154e1546704ee674a586754e66888ee68cc9868ccc168cd5368dc9868dce179039d79438279439d7950e179518a81954481957381e3538816b0881730885c58885c988866688867288d1ae68d1b308d1b828d50e18d518a8d60e1a60573a62668a62744a6278da66668a66754ac88eeaca8c1aca8eeace0e1ace154b18373b1ad28b1e353ca899dca96b0cab98dd1039dd11ae6d11b30d11b82d13b30d13b8ad60573d61544d61573d63154d6318a ++
      wordBlock 24 9 0x3a27443a31543a518a42c382443ab044672854b15454cc9854ccc1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : doubleK4Modes.m7626.check models[6]! input13 = true := by decide +kernel

def input14 : Chunk := ⟨1,
      wordBlock 24 60 0x54cd4154e0a154e0ea67045c674a16674ac267540b67542667545c6888b168897168cd4168dca17902ea79032a7942c279510a79519c81d40b81d42681e21381e22581e32a885ca18866548d1ac28d510a8d519c8d60ea8d612aa6045ca6059ca62784a66654ac88b1ac8971aca941ace0a1ace0eab1832ab1ac0bb1ad41b1e213b1e225b1e32aca88b1ca9625ca9784cab80dcab816cab8b1d102ead1032ad11ac2d13b0ad6045cd6059cd61584d63054d63171 ++
      wordBlock 24 10 0x23380d3a505c42b81642c21342e21342e225443b0a44665454b0b154b171⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : doubleK4Modes.m7626.check models[6]! input14 = true := by decide +kernel

def input15 : Chunk := ⟨0,
      wordBlock 24 55 0x8d58e5a66b56aceb56af606ab0626ab1a342b1ab42b1eb56c896e5c8b956ca9981ca9d81cabd8bd0026ad10d31d11d81d1338bd13d31d13d8bd19b42d1bb56d4849cd494c4d5b131d61d81d63556d6358bd63d8b0cc9560d498114a4c416258b1912e51a134222a58b41c9566ac9817a006a7a809c8312e5a724c4ad0131af006ad19342d4809cd581312324c442c98168c956790131819342a6258bac809cd112e5d6006a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : doubleK4Modes.m13296.check models[6]! input15 = true := by decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 24 60 0x68c6c468d6e568d8e57946c479538b7956e581993181e55681e956881931881d3188569c8d10c48d11318d11818d18e58d19318d19818d58e58d68e5a60a6aa62b42a66556a66a6aa66b56aca0c4aca142acab42ace8e5ace956aceb56b18d31b1a342b1ab42b1eb56ca869cca9981ca9d81cabd8bd10d31d11d31d11d81d1338bd13d31d13d8bd61142d61181d61d81d63556d6358bd63d8b2324c442c98168c956790131819342a6258bac809cd112e5d6006a ++
      wordBlock 24 10 0x54b55654c14254c4c454c55654e556670a6a6744c46746c46756e568869c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : doubleK4Modes.m13404.check models[6]! input16 = true := by decide +kernel

def input17 : Chunk := ⟨0,
      wordBlock 24 60 0x54cd5354e0e154e1546704ee674a586754e66888ee68cc9868ccc168cd5368dc9868dce179039d79438279439d7950e179518a81954481957381e3538816b0881730885c58885c988866688867288d1ae68d1b308d1b828d50e18d518a8d60e1a60573a62668a62744a6278da66668a66754ac88eeaca8c1aca8eeace0e1ace154b18373b1ad28b1e353ca899dca96b0cab98dd1039dd11ae6d11b30d11b82d13b30d13b8ad60573d61544d61573d63154d6318a ++
      wordBlock 24 7 0x3a518a42c382443ab0443b30444a9854b15454ccc1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : doubleK4Modes.m9030.check models[6]! input17 = true := by decide +kernel

def input18 : Chunk := ⟨1,
      wordBlock 24 60 0x54e0a154e0ea67045c674a16674ac267540b67542667545c6888b168897168cd4168dca17902ea79032a7942c279510a79519c81942681d40b81d42681e21381e22581e32a885ca18866548d1ac28d510a8d519c8d60ea8d612aa6045ca6059ca62784a66654ac88b1ac8971aca941ace0a1ace0eab1832ab1ac0bb1ad41b1e213b1e225b1e32aca88b1ca9625ca9784cab80dcab816cab8b1d102ead1032ad11ac2d13b0ad6045cd6059cd61584d63054d63171 ++
      wordBlock 24 10 0xd13b163a505c3a519c42b81642c21342e225443b0a54b0b154b17154cd41⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : doubleK4Modes.m9030.check models[6]! input18 = true := by decide +kernel

def input19 : Chunk := ⟨0,
      wordBlock 24 60 0x54cd5354e0e154e1546704ee674a586754e66888ee68cc9868ccc168cd5368dc9868dce179039d79438279439d7950e179518a81954481957381e3538816b0881730885c58885c988866688867288d1ae68d1b308d1b828d50e18d518a8d60e1a60573a62668a62744a6278da66668a66754ac88eeaca8c1aca8eeace0e1ace154b18373b1ad28b1e353ca899dca96b0cab98dd1039dd11ae6d11b30d11b82d13b30d13b8ad60573d61544d61573d63154d6318a ++
      wordBlock 24 18 0x2328c12328ee302d28303b303a278d3a31543a318a3a518a42b98d42c38242c39d443ab0444a58444a9844666854b15454cc9854ccc1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : doubleK4Modes.m7572.check models[6]! input19 = true := by decide +kernel

def input20 : Chunk := ⟨1,
      wordBlock 24 60 0x54cd4154e0a154e0ea67045c674a16674ac267540b67542667545c6888b168897168cd4168dca17902ea79032a7942c279510a79519c81d40b81d42681e21381e22581e32a885ca18866548d1ac28d510a8d519c8d60ea8d612aa6045ca6059ca62784a66654ac88b1ac8971aca941ace0a1ace0eab1832ab1ac0bb1ad41b1e213b1e225b1e32aca88b1ca9625ca9784cab80dcab816cab8b1d102ead1032ad11ac2d13b0ad6045cd6059cd61584d63054d63171 ++
      wordBlock 24 13 0x23545c3a30543a505c3a519c42b80d42b81642b8b142c21342e21342e225443b0a54b0b154b171⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : doubleK4Modes.m7572.check models[6]! input20 = true := by decide +kernel

def input21 : Chunk := ⟨0,
      wordBlock 24 60 0x68c69c68c6c468d69c68d6e568d8e579538b7956e581e55681e956881931881d3188569c8d10c48d11318d11818d18e58d19318d19818d58e58d68e5a60a6aa62a6aa62b42a66556a66a6aa66b56aca142acab42ace8e5ace956aceb56b18d31b1a342b1ab42b1eb56ca869cca9981ca9d81cabd8bd10d31d11d31d11d81d1338bd13d31d13d8bd61142d61181d61d81d63556d6358bd63d8b2324c442c98168c956790131819342a6258bac809cd112e5d6006a ++
      wordBlock 24 5 0x54b55654c4c454e5566744c46746c4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : doubleK4Modes.m13242.check models[6]! input21 = true := by decide +kernel

def input22 : Chunk := ⟨0,
      wordBlock 24 35 0x68c95679013180626a819342895d8b8966e58d9b42a4849ca4a6c4a4e6e5a6258bac809cad8931b22d81b22d8bb2626ac90931c916c4c916e5c93931d112e5d2026ad21b42d23b56d6006ad6849c0dc95616a58b1b12e56949817b006aa4a4c4ad8131d21342d6809c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : doubleK4Modes.m13188.check models[6]! input22 = true := by decide +kernel

def input23 : Chunk := ⟨0,
      wordBlock 24 31 0xace094ace16ad6056ed6304ad631b1d916c4d916e5273a4a2754dc4ab9b14ae6946c896e6d09b16d51216f08dd6f504a6f50dc91dd2191e36ab484dcb4e094b5e121b6056eb605b3b6616ad902ddda036ada304ada83b3dab094dab1b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : doubleK4Modes.m7068.check models[6]! input23 = true := by decide +kernel

def input24 : Chunk := ⟨0,
      wordBlock 24 46 0xf28cd15956615cd011ac3932338cd42e39381d5663a304a3a31b13a504a42b9b1443a4a44669454b09454e09454e16a6704dc6754dc6888dd68896e7903b37942dd7950dc79512181e36a885d218866948d50dc8d51218d6121a6056ea605b3ac88ddaca96eace094ace16ab1836ab1e36aca89b1cab9b1d102ddd103b3d6056ed615b3d6304ad631b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : doubleK4Modes.m6906.check models[6]! input24 = true := by decide +kernel

def input25 : Chunk := ⟨0,
      wordBlock 24 52 0x68c694b082ddd11d2154b14a8816848d61a1aca8cdace0d4d61566d6314a2354dc303a4a305d213a304a3a31b13a504a42b9b1443a4a44669454b09454e09454e16a6704dc6754dc6888dd68896e7903b37942dd7950dc79512181e36a885d218866948d50dc8d51218d6121a6056ea605b3ac88ddaca96eace094ace16ab1836ab1e36aca89b1cab9b1d102ddd103b3d6056ed615b3d6304ad631b1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : doubleK4Modes.m6852.check models[6]! input25 = true := by decide +kernel

def input26 : Chunk := ⟨0,
      wordBlock 24 47 0x273a0a273a5627545c484c534ae6144ae6a56c88b16d09316f086e6f4a566f500a6f50216f505c6f50e1901aa6905ca190625390626a9062a5915ce191dc2191dd0b91e32ab58533b5ad0bb6045cb6046eb66054b6606ab66154d9032ad90333da026ada829dda96a5dab014dab0b1dab18a01c34202a9810314c42726c44acd816ccb42919b42b62d81d916c4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : doubleK4Modes.m9240.check models[6]! input26 = true := by decide +kernel

def input27 : Chunk := ⟨0,
      wordBlock 24 37 0xf48c115a50b15a5441a92a51a9382305aa6305b0a3a36543a375442c89d44365444370d54eca154ece1675a0a68c89d68c8c179012a790131819333886c53886ca18d5b0a8d5b8aa6246ea62544ac809cac80b1b1ec21cab614d11333d11382d6005cd6006a2324c442c981819342⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : doubleK4Modes.m13452.check models[6]! input27 = true := by decide +kernel

def input28 : Chunk := ⟨0,
      wordBlock 24 60 0x54b0b154e0e167045c67046e674a5667545c68889d6888b168ccc168dca168dce17903337943827950e179518a81953381954481d50b81e32a8816a5885ca1885d0b8866548866a58d1b828d50e18d510a8d518a8d60e18d612aa6045ca6046ea62744a66654a66754ac889dac88b1aca8c1ace0a1ace0e1ace154b1832ab18333b1ad0bb1e32aca889dca88b1ca96a5cab8b1d1032ad10333d11b82d13b0ad13b8ad6045cd6046ed61544d63054d63154d6318a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : doubleK4Modes.m9078.check models[6]! input28 = true := by decide +kernel

def input29 : Chunk := ⟨0,
      wordBlock 24 60 0x54e15467045c67046e674a5667545c68889d6888b168ccc168dca168dce17903337943827950e179510a79518a81953381954481d50b81e32a8816a5885ca1885d0b8866548866a58d1b828d50e18d510a8d518a8d60e18d612aa6045ca6046ea62744a66654a66754ac889dac88b1aca8c1ace0a1ace0e1ace154b1832ab18333b1ad0bb1e32aca889dca88b1ca96a5cab8b1d1032ad10333d11b82d13b0ad13b8ad6045cd6046ed61544d63054d63154d6318a ++
      wordBlock 24 7 0x443b0a4466a554b0b154b15454ccc154e0a154e0e1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : doubleK4Modes.m7620.check models[6]! input29 = true := by decide +kernel

def groups : List ChunkGroup := [⟨doubleK4Modes.m7794,[input0]⟩,⟨doubleK4Modes.m7632,[input1]⟩,⟨doubleK4Modes.m13410,[input2]⟩,⟨doubleK4Modes.m9036,[input3]⟩,⟨doubleK4Modes.m7578,[input4]⟩,⟨doubleK4Modes.m13248,[input5]⟩,⟨doubleK4Modes.m13194,[input6]⟩,⟨doubleK4Modes.m13620,[input7]⟩,⟨doubleK4Modes.m9246,[input8]⟩,⟨doubleK4Modes.m7788,[input9]⟩,⟨doubleK4Modes.m13458,[input10]⟩,⟨doubleK4Modes.m9084,[input11]⟩,⟨doubleK4Modes.m9084,[input12]⟩,⟨doubleK4Modes.m7626,[input13]⟩,⟨doubleK4Modes.m7626,[input14]⟩,⟨doubleK4Modes.m13296,[input15]⟩,⟨doubleK4Modes.m13404,[input16]⟩,⟨doubleK4Modes.m9030,[input17]⟩,⟨doubleK4Modes.m9030,[input18]⟩,⟨doubleK4Modes.m7572,[input19]⟩,⟨doubleK4Modes.m7572,[input20]⟩,⟨doubleK4Modes.m13242,[input21]⟩,⟨doubleK4Modes.m13188,[input22]⟩,⟨doubleK4Modes.m7068,[input23]⟩,⟨doubleK4Modes.m6906,[input24]⟩,⟨doubleK4Modes.m6852,[input25]⟩,⟨doubleK4Modes.m9240,[input26]⟩,⟨doubleK4Modes.m13452,[input27]⟩,⟨doubleK4Modes.m9078,[input28]⟩,⟨doubleK4Modes.m7620,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[6]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span7794 : doubleK4Modes.m7794.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span7632 : doubleK4Modes.m7632.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13410 : doubleK4Modes.m13410.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span9036 : doubleK4Modes.m9036.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span7578 : doubleK4Modes.m7578.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span13248 : doubleK4Modes.m13248.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span13194 : doubleK4Modes.m13194.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span13620 : doubleK4Modes.m13620.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span9246 : doubleK4Modes.m9246.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span7788 : doubleK4Modes.m7788.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span13458 : doubleK4Modes.m13458.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span9084 : doubleK4Modes.m9084.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input11 verified11).append (ModeRow.Span.leaf input12 verified12))

theorem span7626 : doubleK4Modes.m7626.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input13 verified13).append (ModeRow.Span.leaf input14 verified14))

theorem span13296 : doubleK4Modes.m13296.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input15 verified15)

theorem span13404 : doubleK4Modes.m13404.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span9030 : doubleK4Modes.m9030.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span7572 : doubleK4Modes.m7572.Span models[6]! 0 2 :=
  ((ModeRow.Span.leaf input19 verified19).append (ModeRow.Span.leaf input20 verified20))

theorem span13242 : doubleK4Modes.m13242.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span13188 : doubleK4Modes.m13188.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span7068 : doubleK4Modes.m7068.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span6906 : doubleK4Modes.m6906.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span6852 : doubleK4Modes.m6852.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span9240 : doubleK4Modes.m9240.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span13452 : doubleK4Modes.m13452.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span9078 : doubleK4Modes.m9078.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span7620 : doubleK4Modes.m7620.Span models[6]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.doubleK4Rows0
