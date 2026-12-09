module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows35

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0x98b1a681a9a30b30abcf4ab3d62d42d75d54d847b615ed9a3b674e0cd9035ad0ed843da20f6a856f1166485d9419324654919b28695b1ad7234818f2b6503394a02548195bc6601d98a0266ca9a86e6a899ab2730adccc033364cd2073902d4c035481d846f6280d92176b5c0c6ae3883d7456302b8e202503595216601e99b3b3903ced8f5485 ++
      wordBlock 18 42 0xd6a064c89a8673cac1530459538f0aa3cea9735356b1d5c475771d9c283b640ee9067491ad2e34a88d2b6563695b5a56f29922334a8ce2035500d64436500da2036918dad676b5b0c3b8517315614619d18b1a38c28e88e5813970565cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m4546.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 18 60 0xd9d38b02e2d400b5ad2ee90bda22f6a8d03335400d6363640cd91337650e01d39400e9023a469302e4c99938404ed855033549d1563656101601d5891167495a06d68405ad316b5ccca033364cd2a73902ced875300d52075712d644f6280d8c036689d9d276b4c38c1954452c0acb3002e40cdd9538079302b4d1013b63540d55440ced8f3cad ++
      wordBlock 18 37 0x35135cca1b5133d5dc4d99237648e9184c9813b645856d6b5bce4036488d95276918dad6cb2262e88cbba334e10d5853983934294e10d3943555055c1559035660ecc2af312bcf4ab3d62d42d75d54d847b615e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m4546.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x4646a2c64306acc78a445791d544b69620f58ab864b4b252a496d129cc8a81a2a468ca0c4584516d14a4694234509d14c6c850a614a985b461a998b08a2da2909d0942d256b4979226c6caba3316b5181a4606d195b499d9281b4a56d2c644b591467651d3a1cd588bda2a1c908da42f692a264cad26870aa19498c61c2c930a89429498ca4234 ++
      wordBlock 18 1 0xca89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m3088.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0x31620ca0b440b9115e45c591756464412da5509c216d686d722c658b69644c89282e4b4b933a8a6f22a468ca8c32d3126f24a4694234509d14b4c536b22c628b38895ad25c489a1b298d8aa1b2a870c5ad4606d2636499d9281b4a56d463651d3a2234888da22f68a872423690bda4cad256a09716268721a1c870b21cac88bc242f04b18a4234 ++
      wordBlock 18 6 0x49cc894ad46469236425b589990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m3088.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0x312b49b9c314a0c70a31e29101e45c5919104a4614270842ba201d883d622e08ae8644c829bc8a91a32d30cb8c45d4526f24a4694dac850a616d18b18a2d628b68a4b4c936b0942d310b4c636498d926764b5914631518d946768735622f4908da4ac9930b497162a864aba1498c5467251d2a1cd490bc09429256a4979126865295a90bd24acc ++
      wordBlock 18 3 0x94ad26648c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m3088.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 60 0x465411d94481d523604a4612da5509c146ca87652236088e822b618b1962da5902ae42709122244c892d2e4cea252a49b5929bc8a91a32a30cb8c336b1171145d451b5949bc9291a509d14dac852a61b5989bca2c628b38a4274936b095ad26c6cab1b2ae90c5ad4656d26764a56d47498734a22f690bd9295888bc242f025c449b19499c92c62 ++
      wordBlock 18 14 0x26a652732931b0911e252a096d626640ab6131320c73232a2ccb4b45b591716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m3088.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0x4a46e44299133494a832a2ccb4b458591cd44755127714a46146ca840ba201d880d62c258b39640ab91220a6f22b688cb8c45b45171145d4526f2536b2142986d662ce28b58a4b4c25e489b1b298d8ab1b310b4c5a9318d9195a4656d26364b5914636870b61cad88bd222f6908da42f692b264c2d2a865263151d2a1cd4250a495a94a56a42f4 ++
      wordBlock 18 2 0x26648c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m3088.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x306acca8b32e2d16564b695407388ac223608ad662b61912224a0b92d2c94a929cc8a81a32830cb4c45c452da2508d14274531b214a986d662c228b68a427492d30942d256b4971225e48a6362ae8cc42d316b4c6364606d195b470a926364a06d295b51d25474e8686e1c2a870b62234888d89a1c2ac6519584a561463292a2e4c2a4a06a4c2c ++
      wordBlock 18 8 0x871b09a992644cca898899a22768a98e4276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m3088.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 58 0x4a98d95ad66d6dc5adb12a6c50db14b5915e66d71cb8ba42b9161145b454b4c531b19a996a469c27472d3294a9a53a696d1ab68ac274b31b1181a4656d1c2a499d9281b4a56d2c644b5914636642b591ab646b599926664da0766a98daa646ae8dc0ad72a26911ba44769d12a81cea076b01dac0f6b1326c4cd498c54632530a94c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible20Modes.m3088.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0xb12b5171645d591a1c471b14b4b656a1985066d719b9c6a261a9986b695c033712a1cb4ba52a29528a56a2a2f0ab696c06bb1422c528b1bcacc6a49bc94234531b1a91a72e32a672b09d2ccac4606d195b498d926764a06d2d64518d990ad681d9aa636a991aba4701d5c076a734aa073a81daa0f6a847ac076b03d91c2c4b1954672666414c2c ++
      wordBlock 18 6 0xb1c3ac70a4686d95ada72b6a276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible20Modes.m3088.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨16,
      wordBlock 18 60 0xb36b51858471512a19509c19a5c66e719d9468e81a9586a661ab6172d2e94a8a54a29d94a8982a918b02aec133b11a2c50845b451751468654274531b19a9966d65c27472e3294a9a53a69529a5b46c274b32b1195b470b526364a56d2c64518c54636530b590ab642b591ad701d5c0ae706b6911ba83daa11bb01d6c4c9b13352c6566641ca8b ++
      wordBlock 18 10 0x656b5ab1b6ad8dada4716b6905dab692c4a9b1426c529⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible20Modes.m3088.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 18 60 0xb12b51716464611cd449bc5985066d719b9c67651aa196ad85ab99a5b5a9918aa462ace5b09c2c508b14a2cd2ab36a916d146865291a536b19a9966d659b996a469a95a6a669ada272d31cb8ca52a6a672a9bcaccecb36b11c2d498d92d64518d94c2d642b5a076701d9c0ad702ba9cd2a7356c076b1326c4cd498c5467251d2a911e4b18aac62 ++
      wordBlock 18 3 0x2c2b6b09dac4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible20Modes.m3088.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨18,
      wordBlock 18 60 0x66d6ec276b0bd916d64b095a9586ad85c48872d2e94a8a8076a135ab696c270b11a2c508b31a9171145d4594a966a659b596a169a99a6b68a94a9a5c46a672ab689181a4606d195b470a91c2d499d9295b519d94c2d642ad91ad666499993681d9aba3701d9c1ad72a26911ba44769d12a846ea11eb01dac0f6519c94c2a72a2d2632499c9281a ++
      wordBlock 18 4 0x715211a1b51bd995ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible20Modes.m3088.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨19,
      wordBlock 18 60 0xb14a5902e641b9915e66d719b9c6a261cb4ba40ba94a8a54a29c54a71b2c508b14a2c6cab36a916d145e451b5949bc92da2531b194a9656a59b1966d65a95a6a669cb4c72e3294a9a5b46a6f2b09d2ccecb36b1181b498d9281b4b5914636519d99992681cda0766a98dc076a446e9cd2a81cea076a846ec076465611c2c6ae85c0ab72a2d4c2c ++
      wordBlock 18 2 0x4a98ec509⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible20Modes.m3088.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨20,
      wordBlock 18 60 0x4686e94ada5c491cd466d71c4a8716a294a8a89c2c133b1222c4a845b45175146d6526f252d314c6c66d659b996a069a91a6a569c27472e3294e9a56a6a6f2aa46ac274b32b2ccecb36b1181a4606d195a470a91c2d4a06d2d64530b590ad646ad99926664daa646ae8dc075a446e911da734a9d15a846ec075b13252c65518c9aba1a84752632 ++
      wordBlock 18 2 0xb1c2aa732⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible20Modes.m3088.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨21,
      wordBlock 18 60 0x51bc94c6a669719b9c67651a3a06a561a9986ad85ada5712a1cb4ba417a9d94ab696c133b11a2c508b1b2acd2a45c45175149bc9291a509d14c6c66a659b596a169a91a72e3294a9a54a6a672a9bcaace2b09d2ccacb36b1195b4a56d90ab642b591ad701d5c076a446e9d12a83daa11ba847ac075465612c65519c9999072a2ec4c84b189ca8c ++
      wordBlock 18 7 0x11a5c656b5ada4716b516d6471511c6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible20Modes.m3088.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨22,
      wordBlock 18 60 0x642799b5c66e719d9468075a9586aa85ab616ae65cb4b736aa94a8a54a296d6aa462c0abb04cec4a8b14a2c6cab36a916d145e451a1946d6526f24b6894b4c66c659b5966e65a95a6a669cb8ca52a69529a56a696d1a9bcaccecb36b1195a4656d1c2d498d94631518d94c2d642b59992702b5c0ae72a26911ba734a9cd5a846ec4cd72a2d295a ++
      wordBlock 18 17 0x2909da427aa09d4a46d9913682daa133b12a6c509b14a6ccad4585919504735126f14b09546ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible20Modes.m3088.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨23,
      wordBlock 18 60 0x45c591cd449bc52c25644799b5c68475a8586ae65c033709c29468a84d6c133b09c2c468b1422c528b19cacc6ab34a916d145d451b5952d314dac656a59b596a169a95a6b68aa672a9bcac2f44606d195a470a91c2d499d94676530b591ab666499993681d9aba36ae92911ba44769cd2a744aa076a846ea11eb01d94632519c94c2a6ae86ac62 ++
      wordBlock 18 4 0x51bd99b1ba899ac276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible20Modes.m3088.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨24,
      wordBlock 18 60 0x4a98d95adb1426c529468711c6c66d71a9586ad8694a8a71b2a035a84d6c133b1422c528b36a92da2531b19a9966d65a81a6a469a99a709d1cb4ca52a69711b09d2cc2c46069181b470b52636499d9281b519d9474e646ad91ad666499993681d9aa636ae8dc1ad72a26911ba44769d12a7456a073a81daa11bb01d94c2a702ad26324a0694c2c ++
      wordBlock 18 1 0x11a1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible20Modes.m3088.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨25,
      wordBlock 18 60 0x66d719b9c6a261ada5701adc5a872d2e906ea52a295a8a71529caca89c2ada5b01aec4a8b16a2c6cab33a916d145d4526f24b6894234531b195a966d65a95a6a669cb8ca53a695a9a9bcaace2b33b2cdac4656d26364a06d2c644b591463651d3990ad681d9aa636a991c075701d9c0ada81cea076b01d6c076470b12c6551d2999906ae854c2c ++
      wordBlock 18 5 0x2909da416e94adb12b51616⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible20Modes.m3088.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨26,
      wordBlock 18 60 0xb12a51c54471b12da5509c195a866141985866971a858716a290aea89c2c133b12a2cdaa4584516d146865291a4b6894274531b19a196a069a99a709d1cb8ca52a694e9ab68ac274b31b2ccacb36b1181a4a06d4631518d94c2d646ad91ad6664999936a991aba36ae91c075a446e911da7356a11bb01d6c4c9b133526314b1954c2a642b92632 ++
      wordBlock 18 4 0xa9cc995ada5c4ac489⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible20Modes.m3088.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨27,
      wordBlock 18 60 0xb0bdac4a9b12b51d54641b9915e661419858668719b5c700cdcb4ba8bc2c508b14a2cd2a4584516d146865291a531b194a966865a91a72d3294a9a53a6a672a9bcaa91ab09d2cc2c4606d195b470b526764a06d2d64518d9467651d394c2d642b5a0736a98daa64701d9c0ad72a269cd2a7356a076b01dac0f6b1326c4cd498c54672a44792c62 ++
      wordBlock 18 6 0x651a1c468728319b5b6ad8e991a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible20Modes.m3088.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨42,
      wordBlock 18 60 0x89d02ba3903d6c035b12244daa842ba1b5c8aa662aa18ab862ce592d2e906ea70b2c06bb30a814e90a468299a109d216d186a664b4ca5b46ada2b09d2cc2cb31b015ad0656c19920664c23660a56c42f61132444cd116b61c2a888d2223688bda2a1b908da42f692a264cada446e911da73569d12a81cea076a83daa11bab192c076b03dac4cd ++
      wordBlock 18 5 0x2ae18755019120644c191b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible20Modes.m3088.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨43,
      wordBlock 18 60 0x88d9a2aa48ad9240ad936b616d686d7222e092d2e96d6ab696c033b01aecc6a09bc8291a10dd04b4c136b226f28b38a4b4ca99caa6f2aa46ac274b30b2ccac056b418d20656c22f608d90236608e9042f6116b61a1b888da22f6908da4cada734aa073a81daa0f6b01d6c076b03d815a80634042f0113221a1c870b242f0a447aac6592a32ac62 ++
      wordBlock 18 4 0x6e704b8c0ae90458d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible20Modes.m3088.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨44,
      wordBlock 18 60 0x644029180a6604b4b88d822aa18ad8640ab92d2e901ea40ba96d6a7152a6f1aa46014e905b441b59109d216d186a661b59a50a694a9a54a6c274b31b2cdac056b423a40a56c42f61132444cd116b61cd5888da22f690bda4ac9930b64cada446e9cd5a83daac64b01d6c0f5b03dac4c9b133415a80656023a0116a21cac92a2ea075ab1964a8c ++
      wordBlock 18 7 0x1b1912e3019130646c2ba4b00bac036⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible20Modes.m3088.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨45,
      wordBlock 18 60 0x902bacc2d0a4602ba111d284daa86d72201d883d622e08ad862ba1a417a96d6a63429ceca80d6ace5b14a014e905e441b5909bc8291a10dd04acc12d304dac86d6626f28b18a2d628b68a4b4ca56a6a672ab38823a41132444cd870b61cd588bd222f6908da4a89930b6a076b01dac0f5b03dac4c9063421cd490bc2911ea735015a910bd2ac62 ++
      wordBlock 18 5 0x1b9c11422209d0ae9240ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible20Modes.m3088.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨46,
      wordBlock 18 60 0xb6944b4b88d822aa18ad862c25902ae4b4b933aa4daaa51a296d6a6342a01da80d6ada5b00aec133b06aec468b12a2cc2ab31a814a906d64291a0a66a14a986a661b598b38a9529a99caace2056b418d20656c19920664c295b10bd84549116b61a1b870b642f692a264c2da446e9cd2a7456a076a846ea11eb01d822f01132222f0b1322ac62 ++
      wordBlock 18 8 0x6c6419130646c1daa0ae8c427692d26c276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible20Modes.m3088.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨47,
      wordBlock 18 60 0x136aa1b5c88a8223608aa862b598ad862ba1902ae448892d2e4daaa40ba906ea76b2a918b01aeccea053a416d105e441b5909bc8299a0b6884acc12d304dac852a61a9989bca2d6292d324daca52a694e9a54a696d1ab38ac274b30b2ccec06348195b08bd0236608e9044c9888da2a1b908da4a89a734aa076ab1921cd492a2ec073056a4295a ++
      wordBlock 18 7 0x19130646c291b0ae92a276064602ba1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible20Modes.m3088.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨48,
      wordBlock 18 60 0xb6961a9c86d72227088a8222b08ad862da5909c242b0a51a29caca80d6ada5b00cec1abb09c2c4a8b30aaccea053a416d105e441b5909bc8291a0a6684acc12d304dac86d6626f28b58a2da2909d294e9a9bcaa91aab38acc6cb32b018d208e9044c9116b61a1b872b61cd288bd24ac9932b6911ba744a1cd4a7352a075056a442f492a324acc ++
      wordBlock 18 9 0x2209da614019131163610ad902b69c2aa70b42ba1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible20Modes.m3088.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨49,
      wordBlock 18 60 0x92d264dad0b6944b4b85b5a23608aa862b61902ae4b4ba417a90eea51a296d6a63429c54a7652ada5b09c2c6cab31a81b5909bc8291a109d04dac86a661b598b18a4274936b294a9a99caa91aab38acc6cb32b015ad0634822f608e90295b10bd845ad872b61cd288bda42f6932b69cd2a81dac075b01d815a80664044c8ab196c4c892a32ac62 ++
      wordBlock 18 6 0x6c644b8c0644c191b0ae90458d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible20Modes.m3088.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span4546 : BetaIrreducible20Modes.m4546.Ranked models[3]! BetaPrefixes.p33 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1))

theorem span3088 : BetaIrreducible20Modes.m3088.Ranked models[3]! BetaPrefixes.p331 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible20Rows35
