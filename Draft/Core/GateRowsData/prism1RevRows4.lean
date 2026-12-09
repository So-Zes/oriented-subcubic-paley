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
public import Draft.Core.GateRowsData.prism1RevModes
public import Draft.Core.GateBlockSpan

@[expose] public section

/-! # Checked boundary blocks for the prism1Rev elementary gate -/

namespace Seven.GateBits.prism1RevRows4

def input0 : Chunk := ⟨0,
      wordBlock 18 27 0x4eb025d4099e6c145b851b4432d50cd828b62a234431305161679cc519828a82eba9c330975c6a883b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified0 : prism1RevModes.m424.check models[11]! input0 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 18 38 0x38289510c73145d59e78d5614e38c14650a29828aa70cae63ae2ebc6a8b3975d538c893538044e022409ad500c5408994a3789ae049e89832300c8c046b90eae4d7549e0ee385ce319d54899e40dd5e2a2ae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified1 : prism1RevModes.m6688.check models[11]! input1 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 18 39 0x17750b3ac4b9e2a638b10c50d5560517567a14e39428aa70cb0baee2ebc6a8b395533044e02246889500c6528dac6b789ae260c8c0469735ae4d6c255ca43b4a9ed52783b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified2 : prism1RevModes.m2314.check models[11]! input2 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 18 37 0x19aa273145e0a29428aa70cac432cc51b8baf270cd0d5750a2d4430893538044e02246889500c5408994a3789ae049e8c0323011ae4d6c255ca43b4a9ed52783b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified3 : prism1RevModes.m370.check models[11]! input3 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix012111.fits (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 18 26 0xb0957290ece544a98e34431305158d55859e73145d59e8538e60a2a0baea70cb8baf0975c6a883b8e1738c675522679037578a8a04ebae147550c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified4 : prism1RevModes.m208.check models[11]! input4 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01212.fits (by decide +kernel)

def input5 : Chunk := ⟨0,
      wordBlock 18 21 0xed2b56979a58c8dad692e2d2544377516e786ceb32679137564a89a58e7b14624eba4b8eb70cb2147250cd25575aa2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified5 : prism1RevModes.m154.check models[11]! input5 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01221.fits (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 18 35 0x2bb30b2b1b5c98d72675d08d742ce2e255631a6b58e3463951aeb8b5d630e544558c0c544318c14388518c18388c2153888ce32b41179142355039545e65ad5a78c8a03a3815a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified6 : prism1RevModes.m9238.check models[11]! input6 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input7 : Chunk := ⟨0,
      wordBlock 18 33 0xe2e238e55556355631e61579e5638d18e546ba0eaeb3b5c23d758c39511563062e21463060e218544e2153888ce32b5503954235517996b569e32380e8e05638b5a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified7 : prism1RevModes.m7780.check models[11]! input7 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input8 : Chunk := ⟨0,
      wordBlock 18 36 0x208d4e22b38e89042b55079554c79e32081e8e0d638d1aeb8b5d51d758c39511563062e2214ac31510c63050e21463060e230854e32b4117914235503996b569e3208b58a03a3815a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified8 : prism1RevModes.m3406.check models[11]! input8 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input9 : Chunk := ⟨0,
      wordBlock 18 60 0x73265d45e77265e06c78cade39d78e96029d8105a043385a9616b5899b2269d89ad6274489e322c0b8b30630e28c5463a169426654239989666a5a0cce9625a5e16a66caa31ab8d6ae3bac30bb0e76ccc1b8caee66cc14af1b32ca21728b5ca3bb3951ceccb4a16d2b1b4b02d42675544d558c899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 11 0x13a0e611b9945e654cd957366e09ad0b6b4adad4370e15c39d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified9 : prism1RevModes.m9076.check models[11]! input9 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input10 : Chunk := ⟨1,
      wordBlock 18 60 0x78285e22378e6a042b8117a05748509a16a089a6226a089aa226b58b3a630e28c5d23ab09503a60e2983a6832ba23a694e6a5962a708aa3a6b10aae2d6b8ceae39ab98db0856c39ab3162e2e2b8caee654b9ca30574c22d72728ca28728e9ce2d74353d29434ab0d2c2b510ad503b5554d55d03b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 10 0x5815162156b285ad0873141cc5873261d45e75631dc58⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified10 : prism1RevModes.m9076.check models[11]! input10 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input11 : Chunk := ⟨0,
      wordBlock 18 34 0x156305ce218b88675134630dc2338688e615408ad1a234c5453a0e52979514c5888d82b56117994b56b631d58c85ad6260e8c05654239838a885eb8b8ae32bc14af38b5ce5474b51d55335563⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified11 : prism1RevModes.m1057.check models[11]! input11 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input12 : Chunk := ⟨0,
      wordBlock 18 60 0x70e15c39d73265d45e781b1e26c789b9e39578e8a02b58117a049985ad6260e89b06274489e1227858b02e30b58c63250999438a540b9838a6615a0cce9625a5b1a9732aa3bab8b5ae346b932b3306e32bb99b3089dc9d1328eece5473b32d0a774a16d295b4a99d2d0f545ed5267554cd558c899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 8 0x4e9596223654cd95736b42dad2b6b505ad82⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified12 : prism1RevModes.m7618.check models[11]! input12 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input13 : Chunk := ⟨1,
      wordBlock 18 60 0x78e55e3a28117a04b585a8216b589a3626a88b3a6300e8c5d2318c9428654239539a60a19838a66a0a539a96b5a5b8a96e6a9ca2b054ae056b8ceae346b908b0962c313b0c6ac39ab3162e650b9ca3052bc22d71574ca037288dca2a728e9ca42b292bd29434b51d4287510ad503b554cd558c3b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 7 0x19ab06b631cc5875631e22378cade353⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified13 : prism1RevModes.m7618.check models[11]! input13 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input14 : Chunk := ⟨0,
      wordBlock 18 60 0x6b609c39d73265d45e77265e26c78e75e3a2810ae049985896260e89ad626c189b1a2c0b8b306300b8c3ca3a0e8e85a50e29502e60e29985666a5a0cae96c1a5b1a96e2a5ccab8ceae346c256b097ac32bb0ccaccc1b8b8ae66cc22d71573c6ccb2744ca4af3951ceccb4a99d2d135499d5530899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 5 0x11b734e8394a5666e09a86e⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified14 : prism1RevModes.m3244.check models[11]! input14 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input15 : Chunk := ⟨1,
      wordBlock 18 60 0x8103a041e810ae04b585ad626988c03a30b58c346540e9508e60a1983a6661599a82885ea539a9654a5b8a96e6a9c22b054ac42ab850ae39ab8e9b0c6acc50b3162e32bb9942e728c15d308b5c55d32708c9ca3288dca28738b5ce5473b30d0d4f4b0ad2d474b53d4287510ad52875508d554c3b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 9 0x66e2651d1aca96b631d45e75631e26878a81e395⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified15 : prism1RevModes.m3244.check models[11]! input15 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input16 : Chunk := ⟨0,
      wordBlock 18 44 0x2e6314351528556351656899ab56a63214e28588e2c0e8e8563ab59538a94e2b0b46cc5eb9caf272bca5333ab5d0d443b510ee305ce21763066e219d44892b33054e015384ad025e4688d500e5408d94b56b632260e8c03a3015a5b8ac25eca4af4b51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified16 : prism1RevModes.m1786.check models[11]! input16 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input17 : Chunk := ⟨0,
      wordBlock 18 33 0x514c1834461a2208d5042b8207839511563062e2398555c238e83831511438860e220cacc21538854e22338cad045e5503954235517996b569e3208b58e03a38b5a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified17 : prism1RevModes.m2758.check models[11]! input17 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input18 : Chunk := ⟨0,
      wordBlock 18 34 0x38e89554c79e5638d1aeb3b5d631563062e239855085e5708e02b58e838318c14388615120cacc21538854e2234117914235508d545e65ad5a78c822d6280e8e03a38b5a6b8aca5ecb4af4d51⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified18 : prism1RevModes.m1300.check models[11]! input18 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011121.fits (by decide +kernel)

def input19 : Chunk := ⟨0,
      wordBlock 18 47 0x31ae20ee305ce219d44cd5146b89518c78e8a278ca5ad696e2ae33ab8d1d297b4b51d5533556306b88278c2a038ad2b2c630b80e2e054d18c3708d31514e839421552979615158855622361179d45e8508e16b59503a54239838a6615a0caee2e2b8caf08b5ce2d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified19 : prism1RevModes.m7456.check models[11]! input19 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input20 : Chunk := ⟨0,
      wordBlock 18 30 0x508554a5e58545d58c85ad6260e8c05650e29503a54239838a832ba5b8ae2e2c22d739512a630ac0e2e630dc0e4e855435158d45cc5e7717a14e28588e6623b9caf3ab5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified20 : prism1RevModes.m1624.check models[11]! input20 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix01122.fits (by decide +kernel)

def input21 : Chunk := ⟨0,
      wordBlock 18 47 0x262e2ab4af16b50ee305ce219d44cc154688dad8c78e55e3a28983ab8d1d2d475563d8547632b06b88278c13544a80e2b4acb18c2e054d18c4c5453a0e508554a5e5854562155888d845e75179d58c8508e16b59438a540e9838a832ba217ae2e2b8caf052bc22d73951⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified21 : prism1RevModes.m1138.check models[11]! input21 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011211.fits (by decide +kernel)

def input22 : Chunk := ⟨0,
      wordBlock 18 41 0x2274c46899958489836c2c2ca5043d5115e306ae2214ac883538388e1a2408ad0235421791ae254531518c5488dad2b78855e32b78e55e3a28107a042b81ad6278c8c34631518c63296b5ae03ab8b5ae33ab8d1d508f545ed55335563⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified22 : prism1RevModes.m6835.check models[11]! input22 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011111.fits (by decide +kernel)

def input23 : Chunk := ⟨0,
      wordBlock 18 55 0xe054381b1029d5426550a165319acc16b3a6053389c22310a8c4ca9744a5dd2c343b0d4f2985ca6374b82d2e6838151508c845e3297908b545ad59ae27838a032b8b4ac88b533544e0e238545032b46b8950e254631942378855e22378cae045e89e3296b5ae03ab815b0857280ed51783a0e1708d02b5ae547558c⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified23 : prism1RevModes.m13396.check models[11]! input23 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix011112.fits (by decide +kernel)

def input24 : Chunk := ⟨0,
      wordBlock 18 60 0x6b50de06c78855e38578e55e45680a76040e8105a0423810ba043381a76266c89a7626b58b02e2cc18c38a31518c6323a0e8e85a94c6a54ce9625a5a9696b5a5e1698c6ac4cab8b5ae35ab8eeb0c2ec32bb0cceccc1c9d13289dca3bb429dd15134a16d295b4a5ed2b1b4b02d42675573d6294899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 15 0x881e408ad023540e75114446979515154565518c5708d946e655cd9b826b265ad2b⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified24 : prism1RevModes.m9022.check models[11]! input24 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input25 : Chunk := ⟨1,
      wordBlock 18 60 0x571619454651d1957466ac1a38d6b161ac9878285e22380ad6041e810ae057489a8226b58b3a630548c55231748c63234138eac29658a59829728a639ab054acc2ab8d1ae3a6c215b0c2ac31ab31632728ca03b288dca28728b5ca3a74353d29434ab0d2c2b4b1ad442b540ed539b554cd62843b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 8 0x39ca1023540cad035346941517454631519a⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified25 : prism1RevModes.m9022.check models[11]! input25 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input26 : Chunk := ⟨0,
      wordBlock 18 60 0x789b1e32b78e89e46e80ad6042e8126604b5899b2268589b0627858b02e300e8c2d630d18c546318c8e83a94c6a5ad696c1a5b1a9732a5e129785a6306b132accceb816ae2d6b8d1ae4cab933b33072744ca03b28eed0a774343d15134a16d297b4a99d2d0f4b44d4267545ed5267554cd6274899d40dcd958478a9604eeae15ac2c2ca507550b ++
      wordBlock 18 14 0x38689085e5438951595463152255708d953366e09ac816b4adad43781b1e223⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified26 : prism1RevModes.m7564.check models[11]! input26 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input27 : Chunk := ⟨1,
      wordBlock 18 60 0x6b4ade0a17888de25478d4de3a27915202b58126204b5813a606b589aa22ce98c03a30138c34631518c5d2318a8d04e94e6a59c29674a5b8a96e6ac152b10aae422b90aae636c250b0c4ec39ab31432708c9ca3280dca2a728e9ca4a3292bd2c434b18d2d474b53d2d53510ad503b54a1d558c3b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 8 0x386891a7046b99518c54669520d5488d9aa0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified27 : prism1RevModes.m7564.check models[11]! input27 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input28 : Chunk := ⟨0,
      wordBlock 18 60 0x6b205ad826b615ad8c781b1e26c78e55e39d79159e46c8108e042b810ce069d8983a269d89ad626ee8b02e300b8c03a30d18c38a340e8d05a3a0ea59b296c1a5b1a96e2a5ccab30bae33ab8d1ae4cab933b0caeccc1c9d132899ca29728b5d15134a99d2d0f4b44d2d475099d54cf5543d55cf589d22675037365611e2a5813bac2c2ca507550b ++
      wordBlock 18 10 0x1abb8e81546dcd51515456552255702d5c23651599b82⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified28 : prism1RevModes.m3190.check models[11]! input28 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def input29 : Chunk := ⟨1,
      wordBlock 18 60 0x78e55e39a7915202b58107a04b5813a606b589a8226e98c03a30138c05630b58c346340e8d04e3ab0a539a9650a595296e1a5b8a96e6ac152b850ae39ac250b097ac30ab0c4ec31ab31632708ca23728a1ca2d72908ca42b292bd15534b08d2c2b4b1ad2cc34b51d4287510ad5287554cd558c3b8a1738467543304d1a266b1a2260da5cc34a98 ++
      wordBlock 18 11 0x1520d571619474652c1a38d6b281ad8a6b631e0a1789a1e38d⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem verified29 : prism1RevModes.m3190.check models[11]! input29 = true := by
  exact ModeRow.check_shared (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Suffix111111.fits (by decide +kernel)

def groups : List ChunkGroup := [⟨prism1RevModes.m424,[input0]⟩,⟨prism1RevModes.m6688,[input1]⟩,⟨prism1RevModes.m2314,[input2]⟩,⟨prism1RevModes.m370,[input3]⟩,⟨prism1RevModes.m208,[input4]⟩,⟨prism1RevModes.m154,[input5]⟩,⟨prism1RevModes.m9238,[input6]⟩,⟨prism1RevModes.m7780,[input7]⟩,⟨prism1RevModes.m3406,[input8]⟩,⟨prism1RevModes.m9076,[input9]⟩,⟨prism1RevModes.m9076,[input10]⟩,⟨prism1RevModes.m1057,[input11]⟩,⟨prism1RevModes.m7618,[input12]⟩,⟨prism1RevModes.m7618,[input13]⟩,⟨prism1RevModes.m3244,[input14]⟩,⟨prism1RevModes.m3244,[input15]⟩,⟨prism1RevModes.m1786,[input16]⟩,⟨prism1RevModes.m2758,[input17]⟩,⟨prism1RevModes.m1300,[input18]⟩,⟨prism1RevModes.m7456,[input19]⟩,⟨prism1RevModes.m1624,[input20]⟩,⟨prism1RevModes.m1138,[input21]⟩,⟨prism1RevModes.m6835,[input22]⟩,⟨prism1RevModes.m13396,[input23]⟩,⟨prism1RevModes.m9022,[input24]⟩,⟨prism1RevModes.m9022,[input25]⟩,⟨prism1RevModes.m7564,[input26]⟩,⟨prism1RevModes.m7564,[input27]⟩,⟨prism1RevModes.m3190,[input28]⟩,⟨prism1RevModes.m3190,[input29]⟩]

theorem checked : groups.all (fun g => g.check models[11]!) = true := by
  simp [groups,ChunkGroup.check,verified0,verified1,verified2,verified3,verified4,verified5,verified6,verified7,verified8,verified9,verified10,verified11,verified12,verified13,verified14,verified15,verified16,verified17,verified18,verified19,verified20,verified21,verified22,verified23,verified24,verified25,verified26,verified27,verified28,verified29]

theorem span424 : prism1RevModes.m424.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input0 verified0)

theorem span6688 : prism1RevModes.m6688.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input1 verified1)

theorem span2314 : prism1RevModes.m2314.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input2 verified2)

theorem span370 : prism1RevModes.m370.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input3 verified3)

theorem span208 : prism1RevModes.m208.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input4 verified4)

theorem span154 : prism1RevModes.m154.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input5 verified5)

theorem span9238 : prism1RevModes.m9238.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input6 verified6)

theorem span7780 : prism1RevModes.m7780.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input7 verified7)

theorem span3406 : prism1RevModes.m3406.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input8 verified8)

theorem span9076 : prism1RevModes.m9076.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input9 verified9).append (ModeRow.Span.leaf input10 verified10))

theorem span1057 : prism1RevModes.m1057.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input11 verified11)

theorem span7618 : prism1RevModes.m7618.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input12 verified12).append (ModeRow.Span.leaf input13 verified13))

theorem span3244 : prism1RevModes.m3244.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input14 verified14).append (ModeRow.Span.leaf input15 verified15))

theorem span1786 : prism1RevModes.m1786.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input16 verified16)

theorem span2758 : prism1RevModes.m2758.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input17 verified17)

theorem span1300 : prism1RevModes.m1300.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input18 verified18)

theorem span7456 : prism1RevModes.m7456.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input19 verified19)

theorem span1624 : prism1RevModes.m1624.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input20 verified20)

theorem span1138 : prism1RevModes.m1138.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input21 verified21)

theorem span6835 : prism1RevModes.m6835.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input22 verified22)

theorem span13396 : prism1RevModes.m13396.Span models[11]! 0 1 :=
  (ModeRow.Span.leaf input23 verified23)

theorem span9022 : prism1RevModes.m9022.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input24 verified24).append (ModeRow.Span.leaf input25 verified25))

theorem span7564 : prism1RevModes.m7564.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input26 verified26).append (ModeRow.Span.leaf input27 verified27))

theorem span3190 : prism1RevModes.m3190.Span models[11]! 0 2 :=
  ((ModeRow.Span.leaf input28 verified28).append (ModeRow.Span.leaf input29 verified29))

end Seven.GateBits.prism1RevRows4
