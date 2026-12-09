module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows36

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xb41d6d0f5b5116d505b7356dd15b847ae4cebab32eb1a0cd9035ad0ed8452f615bc459921765064c919b2a302e8d2a63c2d8f2b65033948da52809734a601d98a02648d9a86e6a899ab26b266ad102b500ae40abc64b49d2d440b5402d6f1b734ae6ca0c6ac50f51857a388396216681eae98eeace0c6b450f61856c66ce952165880b9b3aeac9 ++
      wordBlock 18 30 0xf58e58d0ae98033a21664e3286973503ba40f6b03dad19d2634a8952025636b59dad712b9b2431aa0cd8c615c8e2063c2b948d6528596346681a9a07668859ab3aba66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m4540.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0xd857b674e6c2b5b2666d2a5b8806ee91bdaa741d9d48176101dd9478911e48d7aa26b266ad102b902af192d076b5102d500b5bc6d913b734ae11bb8912e4c9b9b2b30adcca033300ccd933b61d4a035481d5c4b5913d846f615bd8c03648dda46b6b5c75e55e68eae98eeacecf58f5d1575215d67678919e689ae992e246ce40f3b63cf2b73d64 ++
      wordBlock 18 36 0x7aa32bc62d5c45bdad77649e28079222d300b5bdad910b9b26e840ba4633500ced935910d92236880da4636b1bdad65b0ab6c6adbba3741d5e68d7a11ad075b43d6d505b7356e11eb911aeaccd4a17611e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m4540.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0x1857064ce8f0ae5235963465cd59a06a6a1e9ab3b3303ccd8f3ca9d744f611ed8a1b674e0cd9035ad0ed843daa15bc458d2166485d9419b28695b1ad72302e8ca023c2d8f2b6503394a02548195bc65cd29807662809923666ca9a86f30adced875481d8a0031ab143d4615e8e20e58859a07b3d63d74543b631765466ce8e20266ceced8f5485 ++
      wordBlock 18 39 0x357100c6b256359634258d6cf2b033a21664e3ca99aa3330aed5c47668dd9d303b640ee9056f215bd85d9219d246b598d2b65480958da56f29922264c9cd2a33b64d54035910d92236500da2036918da46c31aa0cd8c5995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m4540.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x2e408bba42f6a8d033358d8d7923644cdd9438074e5003a468eb1b4c0b932664e1013b614f1913d64540cd567656101601d5891167495a06d68405a56d6b5ccc2b73280ccc033364cd2a73902ced875481d5c4b5913d8a03648dd9a27691adad70b303348d4e3065911b3d63d7454b300340d4d23634c00dd954c0ad34404ed8d5035551033b63 ++
      wordBlock 18 36 0xdaa335d103ac69695ad4a13668d3846d5036da4636b592d40cbba3348d0d30335414ea1e4d0a534464e10d3c2b55111563559115674e5a07b30abcf5873d62d847b615ed8a1b668ed9d38b02e2d0b4b500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m4540.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 58 0x29bc4c1ab316ad115e465794daa86d7220f588bd496d12a068a91a2ae88c42c460652da2508d14274850a61cd1888ca4b4c256b497922686ca6362a870aba3310a4c42d316b5181a4606d195b498d9295b4b5914631519d9474e530b61a1b870aa1cad873562234888da42f692b264c2d932b49a1c318c92631930a89a19498ca4c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m3082.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x474492366498d210ad244789990268789b1e2ae80ada5445791918466412075519c14c2b8687a2c65908ce44c892d2e4c2b2ac68c5ac32a30cb4c4a4694234509d1474c88bca26f28b18895ad2686ca6362a86caba4316b4c6364656d26364a06d2d64519da1cad8734a223488bda2a1b90bda4cad256a0c5a8470b146728687242f04b18a4c2c ++
      wordBlock 18 6 0x260794233850ba22752a06d191a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m3082.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x313352236508d8911e250b89a1e31321102e4646126354a07529184a5654670536aa2035883d622f5913224aca2ae88c5ac32b31179146565474c52d321cd188bca26f28b18a2d62936b0942d298d8aba4310b4c5a9318d9195a499d94636519d94749530b61cd5888da22f4908da42f6932b5263151d2a1cd488bc242f025e449a194b58a42f4 ++
      wordBlock 18 5 0xca8e26078a81d26648aa1e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m3082.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x501da20f6889d22a64912a499902ae80ada532a2ccb4b45b5923604b5814b4b85b5a1cd08b69644c892b224cab252a4a6f2316b0ca8c336b11711465651b594a4694674852a61ca988bca26f28b18a4274256b49b1b2ae90c5ad4656d26764a56d474988bda42f6932b495a825c58ab19316a119584a5612c65519ca42f092a2c97114b18a4a8c ++
      wordBlock 18 9 0x999548d8e44ce4647a2275912acc1ad464691d12⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m3082.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 55 0x98d62607a44cd930a4942e252a0ab18312a0ca8b440b9236051bca1a1e883d622f5902ae4ca829bc8aba2316b1195951d314b4c850a622f28b58a4dac25e489b1b2ac6caba4310b4c5a946569195b498d9295b518d94c2d872b61cd2888da22f490bda4c2d2ac651958498c5295851d2a1cd4256a49711268661a19⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible24Modes.m3082.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x850b4ca8b465794073536aa223588d8244a8930ae4ca8932ac94a92a068a91a2ae88c42c32d311711465651b594b689474c852a61b59888ca2a1a92d3095ad25e489b1b298d8c42d316b5181a4606d1c2d498d926764a06d467651d25474e530b61a1b870aa2234888da2a1b908da4c2d26870ab19465611c2c4a5624a8b25c452632908d24c2c ++
      wordBlock 18 7 0x2454e48e88a81d850ba442b2a06cca89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible24Modes.m3082.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 59 0x1c54e71531a95e656b599956a56daa66716b69712b09dac4a9b12b6c676530ad9a1c66d71cb4bab69516d1460651a1952d319a196a469aba2709d294a9a846ac074b09d1195b470b526764a06d295b4b591467651d394c2d646ad99926664da0736a98dc076706b5ca89a446e911da7456a076a83daa11bab192c0f5470b12631530a92632⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible24Modes.m3082.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0x6a56daa66716b694ada56b6a276b09d91a1c519c14b4b530ad902e656a19b5c6ae81c033701c9c270716a294a8a56a29716b19c9291a509d14b4c6a469aa62a846aa672a9bcaa91ab09d2ccac4606d26364a06d467651d3990ad646b5a0766ae91c076706b69d12a81cea11eb01d6c076b03d91c2c4b195467266642ac65b132126724b1894c2c ++
      wordBlock 18 7 0x11a1e716b2c4ac48d9995ad6656d9995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible24Modes.m3082.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0x6a56dab63716b690ada8bdac4a9b12b526354a865a3a06a561aba0a42ba94a8a56a296d6a72b29daca8466a270aa462c4a8b16a116d1460651959468651c29509d14674652a59a1966d65c1ac709d1cdaca446694a94656d1c2d498d9295b4b1914631518d94c2d642ad91ad6ae91c0ae706b6911ba846ec075b133519584b195c0ab72a2eac65 ++
      wordBlock 18 10 0x715251a1e4a981c5aca6466c4acb19d195ad6656d9b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible24Modes.m3082.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0xb32b5181e473512635519c19b5c6a981c270a5c5a9d10ab182c07245b451819468651b59470a5474c52d3191a9656a5999166d65a91a6a569aba2706b1cdaca52a69cd1a846aa672a9bcaa91aab68ac0f4b0bd2c4ccb36b11c2d498d92d64518c54636519d94c2d642b5aba4701d9c0ada7356c076b03d6c4cd519c9474a6ae85295a4b18aac62 ++
      wordBlock 18 12 0xa52ba991e52b31c5ac6a999c276a52b69cadb02b6c276b12a6c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible24Modes.m3082.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0x715251a1b4a86d4635656b5aa66716b6a2f6b09dac2f645b5917164b1814670530ada9586a981ca8872d2e9716a8466ac60b09c2c4a8b19cacc2a45c45195966d65a91a6ae8a94a9a7446a672a9bcaa91a46069181b470b5281b519d94749530b591ab646b599926664daba3701d9c1ada446e9d15a83daa11ba847ac0f6530aaa11d498c92c62 ++
      wordBlock 18 1 0x12a66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible24Modes.m3082.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0xa99daa91bab18ec4a9b19d9181e468712d6151bc94c2b668719b5c6a461a95872a21cb4ba52a29d10aa462c4a8b36a916d149bc94674656a5999166c659b596a569aba26b689cdaca446695a9a5c469cd1a7446a6f2b03d2c274b1331195a4656d2636499d9281b4b59190ab681cda0766a991aba4701daa073a81d9195851d29ca8b4a5694c2c ++
      wordBlock 18 12 0x468799a1eb10aec4ab716b2c674470ad1cd24a98d2a646a99aa276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible24Modes.m3082.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0x68e96c670b12b2c6744686d95ada50b694ada5c4ac4ad473512635716a294a8ab182c27045b45195946d654274519d14b4c646a595a966645a91a6a569aba2709d1cb4c736b295a9a7346a11aa9bcac074b1331181b470a91c2d4a06d2c64530b591ab646b599926664daba3706b6911ba44769d12a7456a11bb01d52c65530a9aba1498c9ca8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible24Modes.m3082.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0x716b6a2f645b5917164b1814670656a1a3a06a561ca8872d2e96d6a5c5a9d10a8466c4a8465651b594a4694274519d14dac642a594a966d65a91a6a989c274a52a69711a7446a0f2a846aa672b32b2cdac4a56d2c64519d94749642ad91ad6a991c076706b5ca89a446e9d12a83daa11bb01d6c0f6465612c65519c9ca8bab196c4c8499c92c62 ++
      wordBlock 18 10 0x52b394ac84a999c549716b11cd2519d5995b66655aa66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible24Modes.m3082.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0xb12b6ccad47351281d4a86546f266d71a9186a561c1aa72d2e90aea52a296d6a7442a119aa462c0abb12a116d1460651a19470a54b4c646a595a96a569aba26b689c1ac736b29119a52a695a9a5c469cd1a83caa6f2ab68ac0f4b0bd2c4cc465691c2d498d92d64518c54636530b590ab642b59992a7356a11bb1335195851d2990ae6ae85ca8b ++
      wordBlock 18 12 0xb1a2694aeb12ad4acc716b1995b6a56e90ada72b69d13b02b6c4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible24Modes.m3082.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0xb19c1aa66716b6c27645c591cd449bc52c60530ad991866d71aa60709c29716a64629d10ab182c072b09c2c67245b45195951d314b4c656a59b596a469a95a736b295a9a99caa6f2b0bd2c4cc46069181b470b526764a06d4676530b591ab646b599936ae8dc076706b6911ba44769d12a7456a0f6a846ea11eb01d94c2a6ae86a11d498c92c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible24Modes.m3082.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 60 0xa99dac4a9b19d9181e46871281d530ad902e668719b5c6a561ab6172d2e94a8a7442a035a8466ada5b12a2cc2ab36a919594b6894274652a5a81a6ae89c27472d329711a7446a11ab01d2c27446069181b470b52636499d9295b4b591467651d394c2d642ad91ad666499993681cdc076706b6911ba7456a11bab1911c2c530aaa11d498c94c2c ++
      wordBlock 18 8 0x715251a1eb12ad463566655aa66716b6a276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible24Modes.m3082.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0x6656d9a1b6a99a94ada81d2a676b09dac4adb19d91a1c49bc5467052d2d4c2b716a294a8a83c6ada5b12a2c5a845b45195946d6526f252d3191a9656a5a95a6ae89ada2709d1cb4ca9bcaada2b01d2c2f4b32b2cdac4606d2636499d9281b4b591474e642b59992681cdaa63701d9c0ada81cea076b01d91c2c4b19599906ae85c073ab195295a ++
      wordBlock 18 5 0x2a674b12b2c674473492a64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible24Modes.m3082.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 59 0x1c5acb12b195ad66655c5ada5c4ac4a9b12b52675530adaba0716a290aea52a296d6a76b2c5a845b451819509d14674652a5a91a6ae89c274736b294a9a5b469cd1a846aa91aab68ac074b09d2ccac470a91c2d498d9281b4b1914636530b591ab646b599926664daba36ae91c0ae706b6911ba44769d15a846ec4cd498c54c2a66641281a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible24Modes.m3082.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0xa52b6991aa72b6c276b12a6c4ad530ad9b5c6a981c03372d2e9716a7442c67245b45181946865291a508d1474c52d3194a96a469aa62701d1c27472d3294a9a5b469cd1a846aa672a9bcaa91a470b52636499d9281b4b5914676530b590ad681d9c076702b5c0ae72a269cd2a81cea0f6ab192c0f5b13351c2c498c54672b01cec4c84b1894c2c ++
      wordBlock 18 8 0x71539c54c66579981b6656d9a1b6a56daa66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible24Modes.m3082.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0xa46c44ce12b2610ad86d6e2364903da42f5b30b445ab842ba1b5c883d622f592d2e96d6a83c6ada5b30a816d10634423a20a46842741153214a985b461cd18b68a4b4ca52a69cd1aa46ac074b09d2cc2c056b419930a56c42f61132444cd116b61cad888d222f68a86e423692b264c2d932b6911ba744aa076b01dac4cd86872a11db01ce1a19 ++
      wordBlock 18 6 0x12b3a115b0ae8a98d1aa0681995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible24Modes.m3082.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 60 0x852b620f688d922b63902b640f605b5818d608e9429181152e1b5c92d2e98d0a73429dacab182c67209bc8291a116b04b4c88bca26f28b18aa6f2b30b2cdac056b4195b08bd823a410bd845ad8686e1cad888d2223688bda2a1b908da4cada734a9d12a81cea0f6a847ac075b01d815a80634044c88687222f090bc2ac65b01cec4c8932b2ac62 ++
      wordBlock 18 6 0x6c784aca86d7819951133a10ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible24Modes.m3082.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 60 0x113384ac9842ae10ad903da42f50635829181152e10ae85b5a20f588d8223a0898c62b61912a24a88a83c6a6f1aa462ac6005b4418d1109d045ac136b216d1909d29429a52a69cd1a7446c074b32b015ad0656c22f608e90295b10bd844cd1152445ad872b64ac9932b6a0f6ab192c075b03d6c0f6b133415a808d8023a0872b24a8bab1964a8c ++
      wordBlock 18 10 0xaa06610ac89bd644aba635ac4aba6344191b0a46c2ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible24Modes.m3082.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0xb32b415ac063582ba1109c216d686d722035883d64acaa7342a0f1aa462ac60b01cac67205e441b5908e88291a12b304b4c85b461b5988bca2d628b68a4daca52a69cd1a9bcaa91ab03d2c4cc08e9042f6113361cad8735622f488bda423690bda4ac9932b69cd5b01dac0f50634022f0113221cd488bc242f0a447a9cd4056a4295a90bd2ac62 ++
      wordBlock 18 6 0xa63582ba211d30427691a3acc2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible24Modes.m3082.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0xb00d6c276b133acc2d0635823a50a46045ab85b5a423391bca4ac8930ae4caba5c5a98d0a7342a035a8466ac60b00cec672b30a814a906d6426f20a4682da286d661ca988bca26328b68a9119a52a69d11a99caa91a056b418d20656c19920664c22f60a56c4549116b61a1b8a86e42f692a264c2da83daa11bb01d822f01132242f0a8476c4c8 ++
      wordBlock 18 15 0x4acea63581b190ae8a10a9883ca10ab86d6e20f68ad8e942da634a9c2da744ea033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible24Modes.m3082.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0x8ad8e902ba634aa276aa46ec276056b019180657829180ae84454b840ba1a1e86d7223608ae8640ab912a24a8892b2a4c2b932a2a0f1b12a2cdaa05e44199106d6423a209bc82da2116b04acc12d3214a986d661ca988bca26f28b68a9119a7346a0f2b30b2cdac06648295b888d22236a81dac076065602360868721cd492a2ec073056a442f4 ++
      wordBlock 18 12 0xac6ea81bb10aec4ab0ae8a10a98ae8a98d10646c291b12b262366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible24Modes.m3082.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span4540 : BetaIrreducible24Modes.m4540.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span3082 : BetaIrreducible24Modes.m3082.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible24Rows36
