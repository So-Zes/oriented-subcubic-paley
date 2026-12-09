module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible9Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible9Rows35

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0x18b1a38c28e88e3c2b948d65813963465c1598b1a68c29ab3ab12baeb86e05eb911aea5cbac6833640ce9035ad0ed843da20f6a852f615b4465491a56c6b4c8c0ba32808f0b652809520656f19734a6280992366a1b9aa26b266ad402b902b43dad244b5402d6d1b640ee244b9102e4c9b9b2a58859a07aeace143d85d9519b3a38809a06eba64 ++
      wordBlock 18 32 0x15e56ba6014d1063841a66a3ce28f3aabceab71503b640f5903dac0f6b467491ad646b5b8c0b6342d8d2a25480b4c02d6f2b5c4ad910b9b2430ee0c6a83943145cc558518570619d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible9Modes.m4548.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0xccd8f3d2acf58750b5d4a175d13d7551b2466c999b4816e201bba46f6a9d07674911d48176649e24479235e8407aa26b246ad102b902af192d076b4912d274b5102d6d1b5bc6d903b734ae11bb932734a9ce40b3b61d52075712d644f6485d9a276749da46b6b4cdad71d795bab3b3d6375215dd957891ab903ae992e246b9b3aeac9ce40f3d64 ++
      wordBlock 18 37 0x1b4a86d6b5d28075201e28079222b300b49c2d2f6b4c02d6f6b6442e300ba4635500d64436488d94036880da463695bdac6dd0b575ac5d79476655e05e79a35e78aac4aeba66aeb86e05eb933aea5cbac6b312b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible9Modes.m4548.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0x948d652859604e58d19705662c69a07668c29ab3b312bccc0f3ca9cf4ab3d61d42d75d540cd9033a40d6b43b610f68852f615b4458d217650654919b28695b1ad306b5c8d2a63c2d8f2b65033948da56d195bc65cd298a026a1bcc2b73300cd2075481d5c4b5903d846f615bd8a036485d9a276749dad7258850ed8e548596202601e99b3b5485 ++
      wordBlock 18 43 0x23aa015e526a88d5c4057951ab3a5635cf2a35d108ea863cead9c283b640ee906b598d2a2548095b5b34a8cd2b73500ced935480d54035900d94036880da463691bdad6430ee0c6a83943143c4517316654615c1867462c61933a38c28e88e3c2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible9Modes.m4548.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x35400d7923640cd91337650e5003a408e91a3a86d302e4c99938404ed853c2d4f1915033549d1567656101601d5891167495a06d68405ad3330adcca033364ce40b5280d52075712d640f611bd8a036300d92176902da46b6b4cdad70b303348d5342bcf58cb02b2cc00b3a4340d4d23634c00dd954c0ad34404ed8d5440595273b63d52175d12 ++
      wordBlock 18 36 0x3ac695674cc2a7615c2c6b4e9184ed915036da463695bdad276b592d0acd23334c0cd38435614e60e3a879342e4f58d5c1559035660e5a0796846cf2a73d61d4a175d542c0b8b5002d6b4b9022ee90bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible9Modes.m4548.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x50cce146e536aa1b5c933a894a925b44ada2306b0cb8c4456517514a4692da2501d14b4c842a616d1883ca2ce2909d24b4c250b495ad25e549a1b26c6ca6362a86caa1e2ac6caba4310b4c42e316b4c6354606d181d4656d1c2b498d926764a06d295b4b58d4635518d94749870ae1c2d8734a2233888da22f68a87a423690bda4ace930b64cad ++
      wordBlock 18 1 0xa89d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible9Modes.m3090.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x48d9142358b19094a825b58ada5312a0ca0b445711858464411c50488d529184b6954033508cd46ca86d7222a5909c2448892d2ca7322a468c54c32e3126f2536b222e288e8a4b4c936b0942d256b497122686c9b1b298d8aa1b2a878aba4316b526764b1914636530b61a1b870b61cad888da22f68a86e4235908da42f6256b1181e872a222f2 ++
      wordBlock 18 6 0x50ccd4732931a24c6c464692363⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible9Modes.m3090.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x32a26142d8b192442d91234981e32b29191849dc54daa850ba20358898094a926d64ab9a31d30cb4c32e31115945d451cd14754526f24a4694774536b21a99873a626f28ab8a2ba28b38a4b4c936b095ad298d8c42d310b8c5ad318d4c636498d926764b1912d64518d5463651d2622f6908da42f625c4097944607a42f22ae89467451d321cd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible9Modes.m3090.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 58 0x26648ca8948d9142358b19244c925b58981e32a2129184b6964270910ae448892d2c94a931631195146d65291a509d14dac88b8a23a289bca4274936b0942b256b4971225e489a1b26c6ca6362a86cab1b310b4c5ad4606d195b470b52636499d9295b4b5914636530b61a1b870b61cad888da22f6908d642f62ac60c5ac4656622f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible9Modes.m3090.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0x8b192442d910ba44ce25b591794464612918840ba142e86d7220f18a9822a988aa82442b912a24a0b933a894a929cc8ab9a31d30c78c32e3119514734526f2531b14dac8ae8a2ce2936b0942b250b495ad25c4897952686c9b1a26c6caa1b310b4c5ad4606d195b498d926764a06d295b4b5914635518d9467651d261cd292a20aba2465661cd1 ++
      wordBlock 18 4 0x26a664c6c32a26142d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible9Modes.m3090.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x48d9222e6252a0991026e70ada532a20cb08464412918508cd4daa8aa622aa08ad864488933a894a926d64a11a306b0cb8c46345195146d652da2501d14b4c852a620f28b38a427492d309a1b2a86caa1e2ac6d181b46075195b470ad1c2d4a06d295b4b58e1a1b870ae1c2d8734a223388bda423690bda4ac992b3a4c2d932b49b18310ad1959 ++
      wordBlock 18 7 0xa89d911a0aaa126655191a480d92276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible9Modes.m3090.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 59 0x1c46e4b08d46c966d6dab63716b6c489b12b51a1e49bc59b5c6a075cb4ba51b916d14b6894b4c652a5a11a6a669cb8ca52a694e9a5b46a132ab68ac06cb09d1181d4656d1c2b470b52636499d9281b4a56d4635518d9467651d254c2d642b591aa646b5999266655a0746a991aa66701d9c0ada446a911ba744ea076a846ec0764a076c0f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible9Modes.m3090.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0x508cd4b4b531a19856661619a1e66d719b9c68e95c02b700cdc488712a1cb4b732a2906ea52a296d6a5c429daca89c2ada5b04cec2f2b1422c528b1b2ac6f249bc9291a531b1a3a26a469c5ac72e32a2f2aa46ac46c470b526764a0792c644b5914636519d94c2d66649a074681d9aa66701da911ba81d2a076a846eac64b03d92c60519c2c074 ++
      wordBlock 18 11 0x1c468b1c29ab63716b694ada72b6c4ad488d52c254b6954033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible9Modes.m3090.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0xb12b6ccad4765126f152d2d4c68640b995ac661419b1867651a3a56ad85ada5712a294a8a54a295aca5b5a9d94a80d6a918ab696c508b142ec528b14ad16d145d454274531b14dac66a659b59709d1c5aca52a694e9b09d2c5ac4606d195b470b52636499d9295b4b1912d64518d54636519d94c2d646b5c076702a5c1ada81dac076b03c5aa60 ++
      wordBlock 18 10 0x711a1c58ca426595ad66d6dab63712b5c5adb1226c4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible9Modes.m3090.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0x51b294daa66d719b9c67651a8586aa65ab6172e29cdaaa51ba9710a7152a01daa462c270b19c2cceab36a91cd14754526f24a4692da2531b19099645659b596ac69ab9a6b689cb8c736b294a9a5b469ce9a8bcaa91aab38acdac498d92674499d9281e4b5914635518d990ad66649a0766a991c076702b6a076b01dac0f6499c2a0f1519d1474c ++
      wordBlock 18 12 0x711bac70aa9cc995ad716b694ada99d2c4a9b12b51c6c475512035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible9Modes.m3090.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0x6a075ab596ad85c02b700cdc27072d2e9468a5b5a98d6a80d6a270a99c2ada5b00cec133b11a2c50bb14a2c52bb19c2cceab34ad195149bc92da2652a59a9966d65a3a26a469a99a6b68a94a9a53a6a132a8bcaace24606d1c2b470b52636499d9281e4a56d2d63518d94676530b591aa646b59992666569d12499c146706a981ca8846566a11a ++
      wordBlock 18 11 0x1c46847349ab63a99dac0adb19daccad51b294b4b66159985e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible9Modes.m3090.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0x508cd46ca52d2d4daa641b99a1e66d719b9c6ad85c03372d2e91aca51a294a8a9bc6a918ab386c133b1422c50bb14aecceab34a919514734526f24b6894774531b194a966a659b596ac69ab9a72d31cb8ca52a696d1a72a69ce9a9bcaace2b01b2c2744656d26744a06d2d6451d25a0766a999aba4701da911ba81d2a0764656546746ae8ac074 ++
      wordBlock 18 10 0x5282dc4684686d2a1b6a86dab63a89dac4a94687926f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible9Modes.m3090.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0xb12b51c54488d52da551b299b5c689c1a81d6ad85c4a872e2a94a8a80d6a270a9bc6c4a8b1b2acc2bb32a2ccea45d451b594734526f2536b19a9966d65ab1a6ae69c274716b1cb8ca84caada2b11b2c674b31b2cdac4606d181d4656d1c2b470b5295b530b591aa646b5999266655aa64702b6911ba744d2c604b586ac60b03c94674a7346a11a ++
      wordBlock 18 4 0x711a2a09d6a56e94ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible9Modes.m3090.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0x4b6954b4b531a195ac66159985e67651a3a56b695c27072d2e94a8a5b5a9710a635a9c54a71b29ca8a7652a270a99c2ada5b10aec508b142ec528b14aec6ca46345195149bc94c6c536b194a9662659a9966d65a3a26a469a99a736b294a9a8bcaa91ab16b11c2d499d9295b4b1912d64518d94676530b59992ab1912c60519c1aa60a74411959 ++
      wordBlock 18 18 0x711a1c58c508d595ad66c6dab636b691c4ad716b6a676ab692c489b12a6c4adb19daccad488d52c25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible9Modes.m3090.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0xb12b52a6051b29906e66d719b9c67651ab6172d2e94a8a54a296d6a7152c50bb14a2c52bb33aacd2a465451cd14754526f24b6894c6c662659b596ac69ab9a6b689cb8c736b294a9a9bcaada2b19d1181b4656d2636499d126764a06d2d64518d54636519d990ad681d9aa64701d9c0ada81daac64b03d926356a982a0f146565474c6ae8a9cd1 ++
      wordBlock 18 6 0x711a195ad6ad8dc5ada99d2c4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible9Modes.m3090.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0xa42b6a674a99dac0adb32b51c544b69546ca661599b5c66e71a81d700adc27072e2aa035a89c2ada5b19c2c6ca46d6526f2531b19a9966d65ab1a6ae69cb8ca72a69ce9a84caada2b19d2cc6cb36b1181b470ad1c2d498d92674499d9295b4b1912d63518d94c2d646b5999266655aa64a446a911ba744d281d4b5854670706a9474c6ae8aa11a ++
      wordBlock 18 1 0x1a95b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible9Modes.m3090.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 60 0x4a9912a666ad8ec0adb32b52a60508cd4daa66d719b9c6a075a89d6aa85cb4ba51a2ada5b00cec508b142ecc2bb33a919514a4692da2509d194a966a659b5968469a99a701b1cb4c72e3294a9a53a6ace2b09d1181d470ad1c2d4a06d4c2d666499995681d1a0766a999c076702b6911aa446e9d12a744ea074a81daa0f6b01d991acb03caa11a ++
      wordBlock 18 7 0x11a5c533a9c4684686d1cd24a86d2a1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible9Modes.m3090.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0x6ad8e94adb12b51d54488d52c25500cd423351b294daa668799b5c67651ab61700cdcb4b736aa906ea54a295aca7652a6f1b04cec4a8b1422c528b1b2accea45d451b594734526f266a659b596ac69ab9a6b689c06c716b1cb8ca72a69ce9a9bcac46c470b52d64530b5a074681d9aa66701d9ca89a446ea074a81daa11b4b18146746ae8a9cd1 ++
      wordBlock 18 5 0x14a0b711a2c70a4686d9b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible9Modes.m3090.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 60 0x656b5991b6656da95b716b6c4adb32b51d9449bc5a81d6a275c033a89c2c50845d45291a531b19159652a5a11a709d1c5aca52a694e9a5b46a132ab68ac46cb31b2cdac4606d181d4656d1c2b470b52636499d9281b4a56d2c644b58d4635518d94676530b590ad666499995681d9c1ada446a911ba744ea076a846ec076498d52c60b03caa11a ++
      wordBlock 18 4 0x71525c58d711a1c58c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible9Modes.m3090.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0x468791b5c49bc52771500ad403351b294b4b661599858668799b5c66e71a09d68565cb4ba51ba9710a8982c133b09c2c6ca45b45175149bc9291a52d3190996456594a968e89a91a6a669c06c72d31cb8ca52a696d1a8bcaa91ab01b126364a0794635518d94676642b59992681d1aa66701d9c0ada446ea074a81daa11bb03c52635a83c6c074 ++
      wordBlock 18 10 0x711b92a644a999ab63716b694ada89d2c2f6b12a6c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible9Modes.m3090.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0xa76b6a27686d7220f189bc6a01db00cec1aab30aeccea053a416d10a4684374842a620f28b38a2da2909d24b4ca43a696d1a84caace2b01b2c1acb09d015ad06348195b06648199508bd823640a56c42f61132444ce1152445ad870ae1c2d872b61cd2888ce22368a86e2a1e908da42f6932b6911ba744ea074a81daa11bb01daa0f1a83cac074 ++
      wordBlock 18 7 0x211590644c22760ae90458d8ab9a2b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible9Modes.m3090.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 60 0x8ab9a2b63a56b698d2a80cea133a89dacc2d0644046ca12d2e1b5c90ac2448891a22906ea635a9dacab696c033b1422c670b31a0291a10dd0458c88b8a23a289bca4b4caa46ac274b11b015ad06348236410bd845ad8686e1c2d888ce223688bda423590bda4ace930b6911ba81d2a076a83daac64b01d818d608e961ca8a744022f2116b222f2 ++
      wordBlock 18 5 0x2ae6089d8458d12b3a1b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible9Modes.m3090.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 60 0x85b5a22a588ac222b588e962a988aa822aa18ad862c60909c244889282e4b4ba52a29528a56b296d6a71529d94a8076a270aa462c42bb142ecd28053a41951109d0458c842a616d186a664274a6346c46cb31b015ad0a56c44c91133845ad870b62a1b92b264cada81daa0f6ab192c076b03d815ac08e9429591152e1ca8a83c6ac600634445ac ++
      wordBlock 18 13 0x458d883da2364903da46f6b12b6cc2db32b6cdad05b581910089c02918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible9Modes.m3090.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0x91a36c035b02b6c48d064402270109c04aca86d7220358aa862d6190ac24daaa417aa01db09c2c670b34a81b5908b88299a0ae88474c12d304dac842a61a9989bca2ae28b68a4b4c936b294a9a72a6ace2b31b015ad0634842f61133845ad888da22f6908da42f692a264ac9a744aa076a83daac64b01dac0f6b133818d690bcaa0f108bca9cd1 ++
      wordBlock 18 3 0x1b9c88274458d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible9Modes.m3090.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0xb09dacc2db32b419100a460299d109c216d6880762a988aa822b61909c2448892d2e96d6a635aa270a99c2c033b04cec468b142ec52bb1b2acd2bb36a814e90a468299a86a661b5988e8a2ce2a52a698d1ab388195b06648199508bd8295b10bd844c9115261c2d88bda423690bda4ac9932b6911a0635829591152e4a88b03c818d188bcaa0f2 ++
      wordBlock 18 12 0xab86a8580646c1daa076b4227691bda9c2ba70b69dada84cea276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible9Modes.m3090.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0x64401b5c076b026f112b2a2a988aa862d6191bca4b4ba54a29dacab386c02bb00cec133b10aec52bb1b2accea053a4195109bc82ba20b6884dac86a661b59873a62ae28ae8a2da2909d24b4ca5b469ca9a9bcaace2b01b2c27408d8c236410bd844c98686e2233888da22f690bda911ba744aa076a83daac641152e4a8892b2818d1a7346c074 ++
      wordBlock 18 9 0x45280ae681913089d8291b0ae904ace8ad8ea276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible9Modes.m3090.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span4548 : BetaIrreducible9Modes.m4548.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span3090 : BetaIrreducible9Modes.m3090.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible9Rows35
