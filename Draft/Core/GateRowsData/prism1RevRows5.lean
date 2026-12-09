module

public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1Rev elementary gate -/

namespace Seven.GateBits.prism1RevRows5

def input0 : Chunk := ⟨0,
      wordBlock 18 36 0xa6cc2cac6d32634d43d74235d0b55631e7958e546bace18b88e6155708e3a0e0c544518c18388832b30854e2153888ce32b41179142355039545e65ad5a78c822d6280e8e05638b5a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1RevModes.m7078.check models[11]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 33 0x822b208d5041e410ae081e820d6baced75475d630e544558c18b88852b398555c230c544318c1463060e220cace21538cad045e4508d540e65ad5a78c822d6280e8e2d69ae2b297b4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1RevModes.m2704.check models[11]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 47 0x886e33140e06c40a751aa046ac150996b306053389c22310a8c4cac343b0d4f2985ca6374b82d2e6888b533544e0e238545032b46b8950e25463194236b4ade21578cae045e89e323151a5ad6b80eae2d6c215d503b545e0e8385c2319854885e78b8a052bae547558c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1RevModes.m13234.check models[11]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x6b615cc9977265e3a2791b1e46e8126616a588306266c89b0626c289d12278589e32300b8c2d6340e9426650e29503a60e299a9688eea5b1a9732a99b2a8c6aa3bab8d1ae4cac39db8b8ae32bc15cf0899c55131b32ca03b3b32d15134a16d295b4a99d2b0b4b43d517b5499d55335899d6274899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 6 0x4e839615160e75846c6b42dad43⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1RevModes.m7402.check models[11]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x812d606b5883a6268d89aa230158c55231748c63250a19503a54269828660e299a82885ea5b8a96e6a639aa728aa3a6b815ae2d6b8ceb0856c254b0962c313b0c6ac39ab1942e2e2b8caee668c14af0574c22d71574ca03b290aca4af3951cec234b51d2d4f540ed528754e6d54235563d62843b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 4 0x78d4de3a279152041e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1RevModes.m7402.check models[11]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 52 0x33058e12846895505865609ac6e78a86260b8c2c29733ae152c2c1ca5134a9dd5428a98c2b038b98c370393a1550d454a1558d4595a273179dc5e8538a1623898ae6623a9caec2d1c6ad7294c0ed443b8c173885d8c19b886751224accc15384ad025e4688d505e6b63204b58983a30b5a5b8b4b51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1RevModes.m1570.check models[11]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x54631606c58545621560ad59b826a1b9ad0b6b50dd45e77265e06c78e55e3a580a76057385ad6266c89d1227858b02e31518e85a50999503a661599a96885ea5ad69785a631aa66caa31ab30baccceb8d6b0c0eccc1b8caee66cc14af1573c6ccb28eece2d73b32d15134a16d2b1b5099d508c899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 6 0x19e946ae21abb8dd0b4e9594a56⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1RevModes.m6916.check models[11]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0x78e56045e815d214e685a8216b589a3626a889e362ce98c32a318c8d03a3ab09428650e29509a60a19838a661599a82832ba23a694e6a639aa708ac152b80eae2d6b8ceae346c215b0c6ac39ab8caee654b99a2e728c14af0574c22d71ab0c9c232728ca03b28e9caca338b5d2c6b510ad558c3b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 9 0x1635360ad594266b421c39a73161d58c77161e353⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1RevModes.m6916.check models[11]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 60 0x66e09ad8c70a75cc9977265e26e78e89e46c8107a16b58983a26c189b0a26ee8b02e300e8c2d630d18d02e50999438a540e9508e60e2998568332a23ba96c1a5b1a9732a6306a8c6accceb8d1ae4caccc1b8b8ae66cc14af1b32c9d1338b5ceccb429dd0d0f4544d2d0f4b44d2d475099d6274899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 4 0x1abb9522358545846c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1RevModes.m1084.check models[11]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨1,
      wordBlock 18 60 0x77281e2a078e55e3a28107a04b0812d604e98539a26a889ba630ca8c34650e29503a60e19838a60e99985666a0a0cae885ea5b8ab054ae33ab908b097ac31ab1952cc50b8b8ae32bb9942e728c14af08b5c55d3290aca4a3292bcac233951cecc34b1ad2d474b53d4287510ad55335563d62843b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 4 0x4297994b56b631c39a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1RevModes.m1084.check models[11]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 29 0x32d08cb42f5d08d742c823530e55156379e560835aeb3b5d6318b88e6150c544318c14630832b3888d045e4508d542365ad5a78c822d6280e8e0569ae2b297b4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1RevModes.m598.check models[11]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 22 0x16b886d5122178c8153b4ad122356839a58c78b8a052b8903a36b5ae5474951d56303615168386c2344ad592e2b2547258c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1RevModes.m13180.check models[11]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 38 0xdd445b8c16e886ce2204acc99540179123544d8d922364e89ed2b802d6242b8933ab6b5b2056c8d1c903b254cd6978378c16b886d5132054ec234488d5a0e5697992b569632240e8d85636b5a4b8ac85ec94af4951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1RevModes.m7348.check models[11]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input13 : Chunk := ⟨0,
      wordBlock 18 40 0xdd30379516b385ba21b3446d6364e89ed2b7b54624ce8de3292b5ad856b6b5ade32c8d1c9533485ed683b5a5ed6b88e81542979522381ad4378c16b88c8153b08ced2b4488d5a0e5697992b569632240e8d85692e2c94af4951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1RevModes.m6862.check models[11]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 36 0x79a8228eeaecc2ca56b2b1b5c98d72675d08208d5042b69ad5e78c79e56081eaeb3b5d630c544518c18388832b30854e22341179142355039545e65ad5a78c822d6280e8e05638b5a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1RevModes.m2686.check models[11]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input15 : Chunk := ⟨0,
      wordBlock 18 60 0x789ade29d78a8de3858107a0433812ce04ec8589616b589832269d89ad626c489bb22c0b8b30630d18e83a50999438a54239838a6615a0cae96c4a5b96a66cae3bab90eb0976c303b0c2eccc1b8caee66cc227708b5c550f1b32c9d13292ece5473b32d0a774b02d2d0b4b56d42675533d55cc899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 5 0x194b36b62dc38573265d45e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1RevModes.m2524.check models[11]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨1,
      wordBlock 18 60 0x78a8de38d78e69e3a2810ae049e812d214e685a8226e88b3a6300c8c04630ca9508e60a1983a66615a0cae885ea59529735a9c22a8e9ae156b8e9ae4d6c31ab3142cc58b8b8ae32bb9942e728c14af0574c22d71574c6a832708c9ca328a1ce2d73951ceac33b30d2ac34b0ad442b549ed54383b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 6 0x1354dcc9875179dc5877261e255⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1RevModes.m2524.check models[11]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 60 0x77265e26b78a8de39578e8a042b810ba0433812ce16a589b0a26c68b02e30158c3463a169426650e29502e540e9508e60e29989666a5a591296c1a5b1296c6a5b969735ac4cab855ae4caccc1b8b8ae32bb99b308b5c6ccb2744ca2072946ceccb4a9ed2c0b4b42d2d134b51d4267554cd558c899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 5 0x161516b609c38573265d45e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1RevModes.m1066.check models[11]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨1,
      wordBlock 18 60 0x8107a04b48508e14e689a3626e88b3a630b48c2d630ca9428650e29503a54239828666a0a0cae88e9a59d296e2a5b9a9735a9ca2a8e9ae33ab90dae4c2c253b0952c25ab097ac313b3142e2e2b9952e668b9ca30574c22d71574ca437290eca4a74b1ad2d474b53d4287510ad52875508d558c3b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 6 0x70e69cc98789a1e26b78a81e395⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1RevModes.m1066.check models[11]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 37 0x2e2e2d5439e65479a96bb0ab295b2d0bd728460d179e56bb0ed758c3951398555c238e838318c14388615120cacc21538854e2234117914235503996b569e3208b58a03a380e8e05638b5a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1RevModes.m580.check models[11]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 50 0x9533a9730b0b0b2941d2a605d6319e54cc154688d500e6b1ade2a378e56260e8c0323015a5cd6b855d2a7b549ed543b55632a038ad2b2c630b80e2e054d18c4c5453a0e508554a5e5854562155888d845e75179d58c8508e16b59438a54239838a832ba217ae2e2b8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1RevModes.m904.check models[11]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 50 0x95338cc1146889e2a378e55e3a289832b855ae33ab8d1d543b554cd558c94234a03a421506b88278c13544a80e2b4acb18c2e038b81534630dc234c5453a0e508554a5e5854562155888d82b561179d45e8508e16b59438a540e9508e60e299856832ba217ae2e2b8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1RevModes.m418.check models[11]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 60 0x6b50dad816b62de21578955e26b78cade3a5791b1e46e80a760433811b2049e812ce04ec89832266c89b162cc18c04630f28c546318ca54ce9625a591296a5a5cd69784a6306b132ae2d6b8d6b0c0ec39db33072744ca03b28c6ca4bb2946d285b4a56d2a7b4ac2d42675423d543b554cd558c899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 11 0x11ae25463152255702d95446560d9b826a1b9ac6b6b205ad2b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1RevModes.m6844.check models[11]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input23 : Chunk := ⟨1,
      wordBlock 18 60 0x78e89e45480ad6042b8117a049e812d2057481ac206b58983226e889e3630548c2d230ca8c346318aa539a9674a5b829735ac152b10aae036b8b5ae33ab98db096ac313b0c6ac39ab31432708c9ca3280eca2a728e9ca4372929cac2b4553d2c6b4b50d442b5423d517b549ed528f554cd558c3b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 14 0x469c11b7054669522357161957466a81ad8878151e0a178a8de32b78d4de395⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1RevModes.m6844.check models[11]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 60 0x68e15ac816b605ad836b62de26b78a75e39d78e95e456791ba029d8105a041e810ce04b389896269d89ad626c489bb230118c38a30f28d02e3a16a5912966ca5b969735accceb855ae1bab8c6ae43ac30bb0caec333b330728a5ca2d7290ed15134a9ed2c0b4b32d2d1b4b56d42675533d558c899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 6 0x386b15151545655c236560d9b82⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1RevModes.m2470.check models[11]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 18 60 0x78285e26b78a8de38a78e55e39a78e89e45480ad6040e8108e042b8127a04e681a6206b089a8226e88c03230b48c34630e98eac294e6a59429654a5b829728ac152b855ae33ab8d1ae3a6b90dae4d6c30ab0c4ec31ab0caecc58ca28728a9d0d4f4553d2c2b4b10d2d4350a1d442b554cd558c3b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 12 0x445d11a5046dc15022545315c235716194a3652d1a38a68e35ad88⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1RevModes.m2470.check models[11]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 38 0xca439e65479a96bb0ab295b5ca1d742de795aec3b5d631563062e2398555c238e838318c14388615120cacc21538854e2234117914235503954235517996b569e3208b58a03a380e8e05638b5a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1RevModes.m526.check models[11]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 60 0x78e95e456791ba041e8127a04b3815ce20c18830a266c89a1626ec89d1227848c34630f28d02e50999502e54239985666a5a21ba96e5a5cd69784acccab333ae2d6b8ceae346c255b0e76e2e2b8caee66cc22671533c6ccb38b5ceccb4544d285b4a56d2a7b4ac2d2c0b4b42d2d5b540ed508c899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 6 0x6b4adad4373265e215789ade395⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1RevModes.m6682.check models[11]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨1,
      wordBlock 18 60 0x815d216b589aa226e889e3230118c15230d18c63250a19509a60a1983a6832ba217a9660a5b8298e6a99a2a708aa3a6b80dae2d6b8ceae43ab98db094ec39ab1962e2e2b8caee654b9ca3052bc15d308b5c55d31ab0c6cc3280dca437290ecac2b3951d154f4b1ad509b54e6d543b5563d62843b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 6 0x77161dc9878d4de39579152041e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1RevModes.m6682.check models[11]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 60 0x75631e39578e89e46e812ce20c18983a26c18c02e30159438a54239838a661599a968333a591296c6a5b8a9735a99b2a86eacccab8ceae346b932ae4cec255b0c0ae2e2b8caee66cc14cf0573c22671543c6ccb2885ca42f292ece5473b32d15134a9ed2c0b4b42d2d5b5499d5277554cd558c899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 5 0x1025d5488d606c6b609ad85⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1RevModes.m850.check models[11]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1RevModes.m7078,[input0]⟩,⟨prism1RevModes.m2704,[input1]⟩,⟨prism1RevModes.m13234,[input2]⟩,⟨prism1RevModes.m7402,[input3]⟩,⟨prism1RevModes.m7402,[input4]⟩,⟨prism1RevModes.m1570,[input5]⟩,⟨prism1RevModes.m6916,[input6]⟩,⟨prism1RevModes.m6916,[input7]⟩,⟨prism1RevModes.m1084,[input8]⟩,⟨prism1RevModes.m1084,[input9]⟩,⟨prism1RevModes.m598,[input10]⟩,⟨prism1RevModes.m13180,[input11]⟩,⟨prism1RevModes.m7348,[input12]⟩,⟨prism1RevModes.m6862,[input13]⟩,⟨prism1RevModes.m2686,[input14]⟩,⟨prism1RevModes.m2524,[input15]⟩,⟨prism1RevModes.m2524,[input16]⟩,⟨prism1RevModes.m1066,[input17]⟩,⟨prism1RevModes.m1066,[input18]⟩,⟨prism1RevModes.m580,[input19]⟩,⟨prism1RevModes.m904,[input20]⟩,⟨prism1RevModes.m418,[input21]⟩,⟨prism1RevModes.m6844,[input22]⟩,⟨prism1RevModes.m6844,[input23]⟩,⟨prism1RevModes.m2470,[input24]⟩,⟨prism1RevModes.m2470,[input25]⟩,⟨prism1RevModes.m526,[input26]⟩,⟨prism1RevModes.m6682,[input27]⟩,⟨prism1RevModes.m6682,[input28]⟩,⟨prism1RevModes.m850,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[11]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span7078 : prism1RevModes.m7078.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span2704 : prism1RevModes.m2704.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span13234 : prism1RevModes.m13234.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span7402 : prism1RevModes.m7402.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input3 verified3).append (ModeRow.Span.leaf input4 verified4))

theorem span1570 : prism1RevModes.m1570.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span6916 : prism1RevModes.m6916.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input6 verified6).append (ModeRow.Span.leaf input7 verified7))

theorem span1084 : prism1RevModes.m1084.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input8 verified8).append (ModeRow.Span.leaf input9 verified9))

theorem span598 : prism1RevModes.m598.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span13180 : prism1RevModes.m13180.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span7348 : prism1RevModes.m7348.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input12 verified12)

theorem span6862 : prism1RevModes.m6862.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input13 verified13)

theorem span2686 : prism1RevModes.m2686.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input14 verified14)

theorem span2524 : prism1RevModes.m2524.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input15 verified15).append (ModeRow.Span.leaf input16 verified16))

theorem span1066 : prism1RevModes.m1066.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input17 verified17).append (ModeRow.Span.leaf input18 verified18))

theorem span580 : prism1RevModes.m580.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span904 : prism1RevModes.m904.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span418 : prism1RevModes.m418.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span6844 : prism1RevModes.m6844.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input22 verified22).append (ModeRow.Span.leaf input23 verified23))

theorem span2470 : prism1RevModes.m2470.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span526 : prism1RevModes.m526.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span6682 : prism1RevModes.m6682.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input27 verified27).append (ModeRow.Span.leaf input28 verified28))

theorem span850 : prism1RevModes.m850.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism1RevRows5
