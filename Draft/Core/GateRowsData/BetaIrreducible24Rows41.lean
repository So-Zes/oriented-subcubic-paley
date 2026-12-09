module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows41

def input0 : Chunk := ⟨21,
      wordBlock 18 60 0x76201d9137a101e8807a469ea897ad72b02ead102b500af192bdaab40ced076b43dad440b5206d500b734add12b7652e11bb9102e48db9327302ecc2b73266cca033300ccd935033d4a035300d5bc75712d8077615bd89136280d8c0366cad9d25d0f57ab3abd63b857b31abd5e55b9036ed8dd03576349e01e7ab26b02bb5216e549cc6b75035 ++
      wordBlock 18 22 0x76345d9957a119eaccad40ebd62b7356e4ceb95333363cce8b5285d5e475794d9a3b674e6e101b8806e409ba646ed85bba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m1624.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨22,
      wordBlock 18 60 0xcc2af31aaccd8f33a2d5e475794d847b6286d9d3832660cd9034a90d6b439021520458d21664862441923465491a468695b8c99a32808ed863c2d8f6aa5236949d25cd29765262809a86e6a899ab2730adcca033300d40cf5280d5bc7615bd89136300d9d24342b148d4681e8cc0e5d15d5e54523615214681b8cc023b63cc0af31add40d76246 ++
      wordBlock 18 30 0x9a87330a9d5c47668d0e10039001610058801644068401a4623c648f59262409ad6f3264d4bdb56760d0a4342e1665464ce1a0763c2b94c0e5cd598a1a6a1e9ab3a6b1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m1624.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨24,
      wordBlock 18 60 0x2d6b4bb612ee90d481358d8d6f135e48e48d39400e6ca3ac6ceb5c4e1013c2d4f1913d644f6a956f156101591359b2967495a06d691acc0bb30adcc99b3280ccc033364d40cf5274d4c0356f1d8077611bd856f6244d8a00ba6335115588559a3b57952d100bb6335100d67639100e6ce4e20139034f2b55d9559b396880cc0af5792d807b6246 ++
      wordBlock 18 20 0xd84695cd25a46352f6d890366c92e998ea1e4f0ad56355620d6846cc6ab3363d4a175794d8a1b63062d0b4b500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m1624.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨0,
      wordBlock 18 60 0x90bd64cd5240b8942c250b8a11d2b694c033440b9115e4657920354a065281d500ae101e84a1a201d883d622f5900ae4233930aca91a2ae88ada2318d11c29509d1474c52d3214a98734622328a86895ad25e489b1b298d8aa1c310a4c5ad318c5181a4656d26764a56d2d64870aa223492b264cad2a864c632518ca1c2c250a5281a530b24234 ++
      wordBlock 18 8 0x26e8ca01e440ad274e500d6102b8807a40f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m2596.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨1,
      wordBlock 18 60 0x501d54675840ae1c2b91234902e256b09790266409b1e26e90aba0310ad102e44579195e481d522604b1814073519c14840521094b4b530ae101e840ba14a8900ce428090bca4ac892b2a4c2b93348a91a318d1427451d324284256b497122686ca6362a86caba44a56d2d64872b61cd28a87242f6256a09a1c4b1954672872b242f04b18a4234 ++
      wordBlock 18 18 0x89230a91e485709ba0449812265842b2248589234cd9448988ab1e440ad1c6248579236448d99274e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m2596.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨3,
      wordBlock 18 60 0x264409ba428074ab1844079102e460791840480752260498d527494a5652c604b58542705210148428407a12868687a1cd088bd642f2913224aca933489ba12a468ab1a2ae88c5ac336b11c2949d29474c852a61cd188bca4cd4250b497922ae90c5a9318c4c636519d9474988bd24cad25c58aa19519ca1cd4256a497914a5692d6290bd24acc ++
      wordBlock 18 12 0x264591266501c8ab1e4a0794035509da40f590a1a4cd525c409794⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m2596.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨7,
      wordBlock 18 60 0x28478ab1e31c451c62489994075519d610ab872ae2a8c912349790266409ba42ae811c6448d8127494b58147485210a12848aa2642f2913224ac89334895012a468ab1a316b14274519d214a988bc895ad25c48aba4316b5195b499d9295b4b1914676872b622f690bda4a89256a097162ac64c5a84a5612c65519ca1cac90bc24a8b25c452672 ++
      wordBlock 18 7 0x11846842b224858922640f2912ac9913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m2596.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨8,
      wordBlock 18 60 0x518d610ab872ae2a1e90bd495ac25c409794264409ba42ac61102e46079201d498d527494a5652d6151d2210ae8687a1ca888bd642f2912224a8892b2a4cab93348950126e84aba2316b0cdac51d3214a98734622f293350942d26c6ca6362ac6caba4316a5195a4656d295b51d2622f490bd8ab194a561474a873524a8b256a5295a4b58a42f4 ++
      wordBlock 18 7 0xc99289324991328078aa1e500d54236⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m2596.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨10,
      wordBlock 18 60 0x240b8942c250b8971026440a11d2ac60ada5300cd195e4807527494a5652d604b585402b501cd47488687a223588a024233912224a88932ac95012a468aba2318d11959509d1474c852a61ca9888c8979226c6caa1c46069195b470a91c2d499d9295b51d254c2d888d2423692a249a1c2ac64c6324a5614632530aa1c2c92a2c97114a06a4234 ++
      wordBlock 18 11 0x2102c26648aa1e440ad295e518d610ab872ae2a1e900d64235⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible24Modes.m2596.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨14,
      wordBlock 18 60 0x68999c5ada5c4aa274a9bdac6f6b3455195e46d71281d66991aa8972649c993a5b5a9c64a9326a4cda9bc6cd12460651a19509d1474c642a594a96ae89c274a5b469cd1a846ac27446069195b470a91c2d499d9295b4b591463151d3991ab646b59993681cdaa646ae8dc1ada446e9d12a81cea0f6a846ec0f5b03dac4cd498c54632498c9281a ++
      wordBlock 18 9 0x11b6372656a6ce470ad215e48d99274e666559ba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible24Modes.m2596.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨15,
      wordBlock 18 60 0x6698da26668e91c48da51169712a899aa274a8bd9195e46d7146705210191ac66e91c270716a1c843726429500a5c5a9c64a7442c0f2b1b2acd12509d1c274a846aa6f2aa46ac2744656d295b4b591474e646b5a0766a98daba4701d5c1ada744aa0f6a847aac64b01d6c0f6470b12c65519c99990a447aa075ab196c073499c92c62530b2ac62 ++
      wordBlock 18 13 0x11b6364e8193a466999a3a5a4c1a9710712311c2b47189274e4ad9195ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible24Modes.m2596.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨16,
      wordBlock 18 60 0xb335527494ad652b614b5814b4b646b195a866e91a27068e81aa896ae81c488a540296d6a71929d10a8982a270a9326a4cda9406a6f1b14011631465654274642a594a9706b1c274736b29711b09d11c2d498d9295b4b1914636530b590ab6ae91c075706b5ca89a446e9cd5a83daa11bb03d6c0f6b1326c4cd465612958681d5c0ab72a2dca8c ++
      wordBlock 18 16 0x6aa3aa6ce4699193a4a5c42c91346d869911480794b4966655a8836aa2dc5ada744ec6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible24Modes.m2596.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 18 60 0x6a999c27671235ca8eb03c6c6f646d711d64498d527494ad852d6166e91aa60709c1c992736aa9716a7442a4c9a9336a918b0bc2cd12465651b59470a5274a51d314b4c646a595a9666459ba1681c9cdaca5b46a6f2b03d2c2f4b33512676519d94749530b5aba4a7356a11eb03d6c4cd498c546726ae869cd4a83d6c4c8499c9295a4b58aac62 ++
      wordBlock 18 11 0x11b646498192666621a9266a4c1a9710a64591b61716b2c6f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible24Modes.m2596.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨18,
      wordBlock 18 60 0xa8bdac2f6b133ac6f6b345527494a0752b594ad85427051d214b4b530ad988068981a8806a981aa896b695c27071221c4a872649c993a5c5aa119a9402a505b03cac2f0642a594a96a10a9501a5c469d11a9bc9195b470b526764a56d467651d2591ab646b599926664daba3701d9ca89a446ea11e519c94c2a706adca8ba8476c4c8499c9281a ++
      wordBlock 18 18 0xa498ac7114499992666611a9266a5c42c91046d85a3a2a9b291c2b518d591aa66e8daa66a5c4a9d13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible24Modes.m2596.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨19,
      wordBlock 18 60 0x4a5792b5b6698da8836a99aa266a89d9195e49d252b614b5812d6151d214b4b646b194a866e91c4a87220dca88a5402a119a9402a6f1b1bcaccd2465651b5952d3191a9656a59ba16ae89c274a4466a0f2b03d2c2f4b1332ccd446569195b499d9295b4b59190ab681cdaba4b01d91c2c4a561474a6ae85c073702adca8ba7352c0734a5694c2c ++
      wordBlock 18 14 0x46d919a6669221c4aba5c42c273b2442c91346d852b5a676a6a2f2470ad1d62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible24Modes.m2596.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨20,
      wordBlock 18 60 0xa744d1d6449d25281d4b1812d61530ad95a866e91aba072649c99372a229440a8982a4c9a9416a6f1b1bcacd12465651b5949d294274519d14b4c646a595a966e85aba2709d1cdaca5b469cd1a846ac2f4b1331181b465691c2a470b52d6451d254c2d646ad91ad6ae91c075a446ec0754b1954632681d5c1aba8476ac65498c9295a4b589ca8c ++
      wordBlock 18 11 0x11b6447181a27568e96a275b1bd11a1b470ad95ad66e8e9505⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible24Modes.m2596.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨21,
      wordBlock 18 60 0x4718995ada5c4a9c65a744ea2f647191274952d2d9ba4676b1a3a06aa25c5a8a5c5a9c64a7442a119a8982a4c8ab182c2f0b1b2ac6f2b3449195946d654274642a594a9709d1cdaca5c46a0f2b09d126764a56d2c64519d94749642ad91ad6ae91c07572a26911ba744aa11eb01d6c0f64b195c0ab72a2ea075ab196c4c8499c92c6272a32ac62 ++
      wordBlock 18 3 0x11a64a5c411b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible24Modes.m2596.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨22,
      wordBlock 18 60 0xa5c411b61a9b291d624a079c4ada744d1d64498d527494ad652d60652a1988066e91c1aa71221c99272a2296d6a9326a4cdb1bcaccd2458c5274a52d3195a966e85aba2706b29501a5c46a0f2a9bcac0f4b0bd2c4ccb3351195b470b526364a56d463651d254c2d642ae911ba7356a0f6b03d6c0f6642b9aba1702adca8ba7352a0f54a5692d62 ++
      wordBlock 18 4 0xa9b391b6469235aa88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible24Modes.m2596.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨23,
      wordBlock 18 60 0xa899aa2f6b133acd154759127494a0754670661019ba4689c1aa606b695c27072649c993a5c5aa4c9a9416a6f1ab182c0f2b34491b5949d294b4c646a595a966e85c1aca5b46a6f2b03d2c2f4b3351181b465691c2d499d9281b4b591467651d254c2d646ad99926664daba36ae92911ba7456a11eb03d946726ae85c1aba7352a11d499c92d62 ++
      wordBlock 18 6 0xa5c411b61470ad463566e8daa66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible24Modes.m2596.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨24,
      wordBlock 18 60 0xa54169712a899aa276b0476c6764657927494a0752d6051d214b4b652a19a646aa25ada571221c8807264dca88a54029c64a8466a500a9416cd1246d65427452d3190a9652a5aba26b689c274a54069d11a846ac2744656d1c2d4b591474951d3991ab681cda0766a991aba3701d9c1ada446e911da74491c2c4a561463272a2ec073498c9281a ++
      wordBlock 18 13 0x11b646aa229446a5c411b61b19d11c2b4a579403566e8da2666a999c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible24Modes.m2596.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨25,
      wordBlock 18 60 0x470ad2b5b656b59a636a999c48d716b69445a5b4aa2764657927494b18191ac656a19ba46ae81c84372649ca88a8982a445a9326c270b1bc9195946d65467452d3191a9656a59ba16ae89c274a5b469cd1a83cac2f4b1332ccd4499d9295b51d3991ad681cda0766ae91c075b01d6c076470b12c6551d2999906ae869cd4b01cd295a4b589ca8c ++
      wordBlock 18 4 0x46d911c6064e911b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible24Modes.m2596.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨26,
      wordBlock 18 60 0x4686d1c2b66e8dc5ada5c491c644a8652c60656a19ba46aa25aba072649c993a5b5a9c64a89c2a4c9a9bc6c270b1102cd12509d190a9652a5aba26b689c274a5b469cd1b09d1181a4606d1c2a470b526364b1914631518d9aba36ae91c075702b9c1ada446e9d12a7456a0f6a846ec0f5b03dac4cd498c52c65518c94c2a642baa11d4a069ca8c ++
      wordBlock 18 5 0x1aa8ea93391c604a8699481⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible24Modes.m2596.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨27,
      wordBlock 18 60 0xa5c4aa2f6b3355281d4a8654b4b66991a2606a981aa89709c1c843a5c5a9910a7192a260a9326a4cdb1bcacd12460651a19509d1474c642a594a9709d296d1a7346a6f2aa46ac2744656d26764a56d2d64519d9474e530b5a0766a98daa64702b5c0aea73569d12b03d6c0f6b13251c2c498c54672642b9c073a447aa0f5b01cec4c8499c92c62 ++
      wordBlock 18 6 0xa5c411c2b47189274e6698daa66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible24Modes.m2596.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨42,
      wordBlock 18 60 0x8807a4ace933569913b1b3acd1504d9816d606d7024c90933426f112d2e10ae85b5a20f5908ce4632930ae9c64b344818d10b6884b4c852a616d1888ca26328a86a96d1a7346a11ab01d015ad0656c19920664c22f608d90295b10bd844c9116b61cad888d22a1b8a87242f692b264cada744a9d15a81cec0f5b03dac4c9b13362a19908d24c2c ++
      wordBlock 18 8 0x4e8c1ba309d3a26cea9b382ba20a57a102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible24Modes.m2596.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨43,
      wordBlock 18 60 0x8807a9445a5c4a991204d9813a004e9016d608e9424c81152c499012d2e16d68687a402b90bca46ca930ae4cd2a5c5a9910a7192c0f2b1b2ac6f21153045ac12d324284a846aa91ab01d015ad06348195b08d9823a40a56c45ad8734a223488bda2a1b8a872a0f6a847aac64b01d6c0f6056a01990113221cac90bc2a075ab1964234932b2ac62 ++
      wordBlock 18 8 0x95329c638923626ca06654295e840ae1c2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible24Modes.m2596.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨44,
      wordBlock 18 60 0x8aa324cd5a43d69d13b03c6c6f104e9016d6093342548095242b611152e10ae8807622f589bc640ab92a224caba540296d6a64629c64a7442a0f1a8466ac6005b4418d1116b214a9a5c46c074b09d0195b08bd8295b10bd844cd1152445ad8735622f690bda4ac9a846eac64b03d415a806560199008e802958872b22a1992a2ea0f5868664a8c ++
      wordBlock 18 9 0x26ce91b36a6ce842a6991112d261cab8a87a2a8b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible24Modes.m2596.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨45,
      wordBlock 18 59 0x1ba40ad6aa266b03c6c6f604e9016d6063581b5c0932024cd0ae8610ae84a1a16d68687a201d91bca4aca9334a9716a64429d10a9326c6cab344826f212d304dac85b4626f2a5b469cd1a9bcaa91ab1330199208e9042f6113344549872b622f490bda4cada744aa11eb03d6c0f60634042f08a86642f0a7352a0f5056a4295a10bd242f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible24Modes.m2596.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨46,
      wordBlock 18 60 0xa644ecd15063582548095242b610b694454b1234049921264c4b4b85b5a201d880d622358aa26403390bca4ac8932ae9716a7442a119aa462c6cab1bcacd1206d6423a2852a61ca988bca2a1aa5c469d11a83caa91a056b4195b06648199308bd8295b1152445ad8686e1c2d8a86e42f692a264c2da847ac0f608bc0295810bc04548a447aac62 ++
      wordBlock 18 13 0x13a306e8e2ace918d69266842a6201a89b2a9911842ae16d2900d69912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible24Modes.m2596.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨47,
      wordBlock 18 60 0x4e90195e0952025490ae84454b12d2e102e872a22ac990bca4a88932ae4cd2a64429918a7442a119a9bc6c500b3348199106d6426f20b68a16d1872a61cd188bca26f2a44669501a5c46ccd406568195b08bd023660a56c45498686e22368a86e2a1ca446e9cd2a81cea076065602958115221a1c870b24a8ba7352c073056a4295a10bd24acc ++
      wordBlock 18 10 0x6e92a6c9a9b2a1cab8807a2a1ea744ea91b04d801366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible24Modes.m2596.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨48,
      wordBlock 18 60 0xa54169913b345413a406d7023a50ae8445ab12648499388076223589bc62ac9900ae42f291bca4a8892b2a4c2b932a2a4c9a9416a6f1b09c2cd1206564199106d6426f20b6884b4c85b4622f28a86a4284a5b46a91ab1332ccd4056b4199308e9045a9116b61a1b872b6911da744ac075056a0199008e821caca7352a11dab194295a10bd242f4 ++
      wordBlock 18 7 0x2128506e922a88a5b502ba2b1bd2102b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible24Modes.m2596.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span1624 : BetaIrreducible24Modes.m1624.Ranked models[3]! BetaPrefixes.p33 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)))

theorem span2596 : BetaIrreducible24Modes.m2596.Ranked models[3]! BetaPrefixes.p331 0 27 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible24Rows41
