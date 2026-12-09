module

public import Draft.Core.GateRowsData.Suffix011111
public import Draft.Core.GateRowsData.Suffix011112
public import Draft.Core.GateRowsData.Suffix011121
public import Draft.Core.GateRowsData.Suffix011211
public import Draft.Core.GateRowsData.Suffix01122
public import Draft.Core.GateRowsData.Suffix012111
public import Draft.Core.GateRowsData.Suffix01221
public import Draft.Core.GateRowsData.Suffix111111
public import Draft.Core.GateRowsData.prism1RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1Rev elementary gate -/

namespace Seven.GateBits.prism1RevRows3

def input0 : Chunk := ⟨0,
      wordBlock 18 38 0xa6b1abb30d74235d0b69ad69a5ed34ac39511563062e2398555c238e83831510c63050e21463060e218544832b30854e2153888ce32b41179142355039542365ad5a78c822d6280e8e03a38158e2d6ca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1RevModes.m2764.check models[11]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 47 0x8935409ad94a36b1ade26b8127a9735ae4d6c255ca43b4a9ed527b550e06b88278c13544a80e2b4acb18c2e038b81534630dc234c5453a0e508554a5e5854562155888d82b575179d58c8508e16b59438a540e9508e60e299856832ba217ae2e2b8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1RevModes.m8920.check models[11]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 46 0xc6b8950226b1ade2a389e32300c8c2d696b5a5cd6b935d297b4a9ed508f549ed54381ae209e304d512a038ad2b2c630b80e34630dc234c5453a0e508554a5e5854562155888d845e7517a142385ad650e29503a54239838a6615a0caee2e2b8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1RevModes.m7462.check models[11]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 44 0x54031ac6b789ae260e89ad6300c8c04696e2ae156b935d2d47549ed54381ae209e304d512a038ad2b2c630b81534630dc234c5453a0e508554a5e5854562155888d845e75179d58c8508e16b59503a54239838a6615a0caee2e2b8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1RevModes.m3088.check models[11]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 45 0x194a36b1ade26b78a8e9735ae156b935b0957290ed2a7b549ed528f550e6c633615106b88278c13544a80e2b4acb80e2e054d18c3708d31514e839421558855622360ad5845e7517a142385ad6540e9508e60e2a0cae885eb8b8ae32bc14af08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1RevModes.m2602.check models[11]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 45 0x262e25408dad8c78a8e260e8c04696e2a5cd6b855d2a7b4b51d528f550e06b88278c13544a80e2b4acb18c2e038b81534630dc234c5453a0e508554a5e5854562155888d845e7517a142385ad650e29503a54239838a6615a0caee2e2b8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1RevModes.m1144.check models[11]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 44 0x38150e06c46ac1509954285acc16b3a627288c42a3132a5d129774b0d0f2985ca6374b82d2e68845e3297908b545ad5e0e280cae2d2bac544cd515438994236b4ade32b89e32b8b5b0857280ed51783a0e1708c66152217902b578b8a052bae547558c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1RevModes.m13402.check models[11]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x5702d957366e09ad0b6b4adad436b62de06c78a75e38278e75e4568103a04238127a04b3813b220c2899b226b589bb22c0b8c04631518c6323a0e8e85a9625a5a9696c5a5e16b132ae3bac30bb0caec332b33072744ca2d728eed0a774a16d297b4ac6d2d1b4b56d4267549ed54cf5543d55cc899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 8 0x38630e825409ad114146b091b7254545518c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1RevModes.m9028.check models[11]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input8 : Chunk := ⟨1,
      wordBlock 18 60 0x78151e0a17888de2a378cade38d78e6a02b58104e049e812d204e689a6226a08b3a630118c2d231748c62a3413a596296e0a639ab10aae2d6b8e6ae3a6b935b0956c30ab0caec39ab3142cc58c9c2328a1ca3a7290dca4a72b0ad154f4a9ed2cc34b50d442b540ed517b549ed528f5574d62843b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 12 0x409ad1a5054631519a5483594546517994b466a81a38d6b261aca1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1RevModes.m9028.check models[11]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 50 0x15e306ae2234ace011429791a225408994a36b1ade25581ad6300c8e83a9735ae43ac255ca43b54a30ee685ce919dd08985384c90343541b1ac508131a3099a5c234aa00eb885d5119e3088153863102234697951518103a26b58c388cc2346839958c78ad62615ae17ac2e2ca547552b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1RevModes.m4654.check models[11]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input10 : Chunk := ⟨0,
      wordBlock 18 36 0x468893a0e54089518c5888d845e6508d94a36b1add45e7888de2558127a06b585ad6260c89e3230118c54654239838a832ba217a96b5a5cd6b80eae2d6c215b0956e2e2b8caf052bc22d7280ece547540e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1RevModes.m6679.check models[11]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 46 0x381b11ab05426594c665399acc16b3a627288c42a3132a5d129774b0d0ec353ca617298dd2e0b4b9a222d4cd5138388e15140cad1ae254389518c6508de21578cae045e89e32318cae03ab8b5ca03b540ed51783a0e1708c66152217902b578b8a052bae547558c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1RevModes.m13240.check models[11]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x75179dc99789ade38578e75e456813b2057385ad620c189832269d89a9626b589bb2300c8c632340b9508e662599a96886ea5b969784aa3bab332ae31ab8eeae43ab935b0976c32bb0e76e2e2b8caf0533c15cf0899c55131b32ca27728eeca43b38b5ce5474ac6d2ccb4b42d2d5b550ed54cc899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 6 0x611b995736b42dad2b6b605ad8b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1RevModes.m8866.check models[11]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 18 60 0x8109a04b4883a6269889a8226b089ad626e88c04631748c62a318c8d04e5426983a6661599a8288e9a5cd698e6a9c22b30aae03ab855ae39ab935b0856c255b0c2ac32bb0e6ae2e2b8caee728c14af0574c22d71ab0ca03b28a1ca43b3951ceac34553d2c2b4b30d2d43540ed527b54e6d55d03b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 6 0x75631dc5877261e22378d4de454⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1RevModes.m8866.check models[11]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 60 0x70e09d58c77265e26c791b1e46e812ce16b58983a26c189bba274489e32300b8c05631519426650e29508e60e299a968332a23ba96c1a5e1298c1aa306a8eeae2d6b90eae4cab935b0e76e2e2b8caee66cc15cf0899c55131b32ceccb4544d297b4a9ed2d0f4b44d503b54a5d543b5899d6294899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 8 0x58545622560e75a3826b1b1ad2b6b62dad8c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1RevModes.m7408.check models[11]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 18 60 0x78d4de454812d606b585ad620e989ba2278c8c03a31518c5d2318a8c63250a198286832ba217a96e0a5b8a98e6a9ca2a8e9acc2ab815ae156b90eae4c2b98db0956c39ab8b8ae32bb9952e728c14af08b5c55d31b30ca437290ece2d73951ceac33b30d154f4554d2d434b51d509b54e6d62843b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 3 0x1ad8c75179dca0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1RevModes.m7408.check models[11]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x88306260c8983a262589a7626b589b0626c689bb2300b8c05650999438a54239838a6615a0cca88eea5b8a96e5a5ccab30bae156b932ae4d6c2c5b0c2ec32bb0ccae2e2b99b30533c22671543c6ccb28a5ca2d72946ce5473b32d15134a9ed2d0b4b43d2d474b56d527b550ed55135573d6264899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 8 0x652cdad8b6b631d45e789ade4568126604ec⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1RevModes.m3034.check models[11]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0x89a6226b089ba230b58c3a634139438a60a19838a66a0a0cae885ea5b8a9735a638698e6acc2ab855ae39ab8e9ae4c2b935b094ec254b0956c258b097ac30ab1952e2e2b8caee728c14af0574c22d71574c6a8328a1ca43b3951ceac33b0ad154f4a9ed2c2b4b30d2d47549ed543b5553d62843b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 6 0x6b631e38d78e6a04238139a04e9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1RevModes.m3034.check models[11]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 60 0x6b50dc29d75179dc99781b1e255789ae04b3813b2162585ad6266c89d12278c8b02e31518d02e3a169426650e29503a54239838a66a5a23ba9625a5cd69784a6306a86eac4cab90eae4d6c215b0a76ccc1b8caee66cc226708b5c55cf1b32ce2d73951ceccb4544d285b4a9ed2b1b5423d527b54a322675037365611e2a5813bac2c2ca507550b ++
      wordBlock 18 11 0x1518c5708d6151588959423654cd9b8268e09a86e6b1adad2b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1RevModes.m6922.check models[11]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input19 : Chunk := ⟨1,
      wordBlock 18 60 0x6b4adc39a73261d58c77161e21578a8de35379152045e8127a04b4815d216b089ba2278c8c04630548c63250a19508e54e69828660e299a82832ba217a94e6a5b829735a99a2a8e9acc2ab815ae636c39ab3162e2e2b8caee728c14af08b5c6cc3290eca4a738b5ce5473ab0cec2b4a9ed442b54260ee285ce119d50cc1346899ac68898374a98 ++
      wordBlock 18 4 0x540315c585888da38d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1RevModes.m6922.check models[11]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 60 0x75631dc9978a8de39d7915a0416812ce04ec8508e20c28983226c589bb22c0b8b30630c18c38a34168e83a50e29502e540e9838a662599a968333a54ce966ca5b1296e5a99b2a8c1ac4cab8eeb0976c32bb3306e2e2b99b308b5c55cf1b32ca2d73951ceccb4a9ed2ccb4b42d2d5b5099d54cf58a522675037378a9604eeae15ac2c2ca507550b ++
      wordBlock 18 8 0x5085582b5652cdac6b6b62dc39d73265d45e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1RevModes.m2548.check models[11]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input21 : Chunk := ⟨1,
      wordBlock 18 60 0x70e69d45e75631dc5877261dca178285e26b78a8de39a8104e049e85ad626e88c2d234138eac2540e9539a60e999a82832ba595298e6a9c22a8e9ac42ab855ae386b8e9ae436c30ab3162e2e2b8caee728c14af08b5c6a83290eca4a72b0ace2d73b08d0d4f4b0ad2ca34b30d4287510ad55d03b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 6 0x60ad594a6652d1a38d6b161aca1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1RevModes.m2548.check models[11]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 43 0x1ac6b81ad6278ca5cd6b90eae4d74a9ed527b54a32708d2a0e6d6324615b4b8b695106b884d512a038ad2b2c630b81534630dc234c5453a0e508554a5e58545622361179d45e75632142385ad650e29508e60e299856832bb8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1RevModes.m6760.check models[11]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 47 0x1849ea09af093554089e2a38127a300cae1574a9ed5439b58c91856d2e2da5441ae209e304d512a038ad2b2c630b80e2e054d18c3708d31514e839421552979615158855622361179d45e75632142385ad650e29508e60e299856832ba217ae2e2b8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1RevModes.m928.check models[11]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 46 0x6528eb935b0957290ed528f550e6c631b2b56d6324615b438ad2e2b617b6151d94af695106b88278c13544a80e2b4acb18c2e038d18c3708d31514e83942155297961515885582b561179d45e75632142385ad650e29503a6615a217ae2e2b8caf052bce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1RevModes.m442.check models[11]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input25 : Chunk := ⟨0,
      wordBlock 18 24 0xde305ae21b544ed2b40ad55a0e5697992b578b8a052b8903a36158dad6b951b217b252bd563036151b08cc85e44ad592e2894af258c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1RevModes.m13186.check models[11]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 38 0x20630c80e405451215691adec6b7b4ae00e28908e932ba4cd6b6b5adcd7489ed697b5a9e234ace8155488e06b58d038378c16b886d5132054ec234488d5a0e5697992b569632240e8d85636b5a4b8ac85ec94af4951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1RevModes.m8812.check models[11]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input27 : Chunk := ⟨0,
      wordBlock 18 38 0x691adec237b1ae9335ad856b735ade32c855c943b485ed227b5a0ed6a7b5ae20f544578c1ab888d2b3a0550a5e5488e06b58d0386d5132054ec233b4ad1223568395a5e64ad5a58c8903a36158dad692e2b217b4951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1RevModes.m6706.check models[11]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 40 0x32e79435575679e0518538e2ceb9828aa70cac146b10cb3146e2ebc6a8b4355d4288893533044e022409ad1a226528dac6b789ade2a3898329735ae4d6c255ca43b4a9ed52783b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1RevModes.m2530.check models[11]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input29 : Chunk := ⟨0,
      wordBlock 18 30 0x9503ab935b0957290ed543817750b3ac4b9e2a638b10c34431305158145635561679cc517567a14e39428a54e39828a82ebb8b8f0975c6a8b397578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1RevModes.m2368.check models[11]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1RevModes.m2764,[input0]⟩,⟨prism1RevModes.m8920,[input1]⟩,⟨prism1RevModes.m7462,[input2]⟩,⟨prism1RevModes.m3088,[input3]⟩,⟨prism1RevModes.m2602,[input4]⟩,⟨prism1RevModes.m1144,[input5]⟩,⟨prism1RevModes.m13402,[input6]⟩,⟨prism1RevModes.m9028,[input7]⟩,⟨prism1RevModes.m9028,[input8]⟩,⟨prism1RevModes.m4654,[input9]⟩,⟨prism1RevModes.m6679,[input10]⟩,⟨prism1RevModes.m13240,[input11]⟩,⟨prism1RevModes.m8866,[input12]⟩,⟨prism1RevModes.m8866,[input13]⟩,⟨prism1RevModes.m7408,[input14]⟩,⟨prism1RevModes.m7408,[input15]⟩,⟨prism1RevModes.m3034,[input16]⟩,⟨prism1RevModes.m3034,[input17]⟩,⟨prism1RevModes.m6922,[input18]⟩,⟨prism1RevModes.m6922,[input19]⟩,⟨prism1RevModes.m2548,[input20]⟩,⟨prism1RevModes.m2548,[input21]⟩,⟨prism1RevModes.m6760,[input22]⟩,⟨prism1RevModes.m928,[input23]⟩,⟨prism1RevModes.m442,[input24]⟩,⟨prism1RevModes.m13186,[input25]⟩,⟨prism1RevModes.m8812,[input26]⟩,⟨prism1RevModes.m6706,[input27]⟩,⟨prism1RevModes.m2530,[input28]⟩,⟨prism1RevModes.m2368,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[11]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span2764 : prism1RevModes.m2764.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span8920 : prism1RevModes.m8920.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span7462 : prism1RevModes.m7462.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span3088 : prism1RevModes.m3088.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span2602 : prism1RevModes.m2602.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span1144 : prism1RevModes.m1144.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span13402 : prism1RevModes.m13402.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span9028 : prism1RevModes.m9028.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input7 verified7).append (ModeRow.Span.leaf input8 verified8))

theorem span4654 : prism1RevModes.m4654.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input9 verified9)

theorem span6679 : prism1RevModes.m6679.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input10 verified10)

theorem span13240 : prism1RevModes.m13240.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span8866 : prism1RevModes.m8866.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span7408 : prism1RevModes.m7408.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span3034 : prism1RevModes.m3034.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input16 verified16).append (ModeRow.Span.leaf input17 verified17))

theorem span6922 : prism1RevModes.m6922.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input18 verified18).append (ModeRow.Span.leaf input19 verified19))

theorem span2548 : prism1RevModes.m2548.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input20 verified20).append (ModeRow.Span.leaf input21 verified21))

theorem span6760 : prism1RevModes.m6760.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span928 : prism1RevModes.m928.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span442 : prism1RevModes.m442.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input24 verified24)

theorem span13186 : prism1RevModes.m13186.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input25 verified25)

theorem span8812 : prism1RevModes.m8812.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input26 verified26)

theorem span6706 : prism1RevModes.m6706.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input27 verified27)

theorem span2530 : prism1RevModes.m2530.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input28 verified28)

theorem span2368 : prism1RevModes.m2368.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input29 verified29)

end Seven.GateBits.prism1RevRows3
