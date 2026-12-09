module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible19Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible19Rows5

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0xd89d032f60d32438d20e64839aa14e9054c9153c4554918d7063a4196b468ca1a64a322e8cbda3a898eb263cd29686e5a3396a065a8996b466c1d9b0b66cad9b34b36a9cdc0b3712cdd875113d446f5364d5a075689d5d276364d9c4a5aac9b3d73719cdd7834d10d564534c14eb059631965468f21a68a321e8cb3b6085d9c6a5a2b9b0d66cf2 ++
      wordBlock 18 28 0x1911455119b69732aecd8bb36d6cdd9a5d949aa333266d40cc32d60e32865a58cb5b514bd458c391a0e58854a9156a462f4989d262f4cc07b311ed40af50ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible19Modes.m1270.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 18 60 0x4e06938624e56939a2576b166f259d6b301ecc11b3106cc47b315ed420f50abd80d76105d89d0b62e2d8d8b7122de48b7a22dea8da3336c0cdb1336e50dba4390b4e7023ae91362e4d99936764dd253761560cd595b571915d645b0756c645b5316d64cda073689d444f511bd4d935689d823760add8d716c7239655582bd4d30e71a571d16c74 ++
      wordBlock 18 45 0x36065d422f6075d83d4da8936bc56992cdc473766d4993328ed4ab0b4a92ed84e48d3a870eb4c4e1093c2a4f6895d9459b2b30aecc99b3306d4a1356f1d5c47611d39695594bd452f5163d5d84ba192e8a4baa92ec64bba9352a4d4d135444d591356a4e6f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible19Modes.m1270.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 56 0x320ccc9ab448ba241d2ae8cc1ab316b4cb4b4656d20354b695474e536aa16d68735622f692d2c959525c689bab49d792863933d4a41d290c4a51d29694aa31328cd162e47571462a520ad4832521cd494b8487a122c84aba12d6870722c1d928cc9a1c2a8651c2c498c54632530aa1c2c930a8a61932ead175e868b22cf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible19Modes.m3052.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 54 0x333c8c833326a1122c44d71135e2447899902b694c488316b5191046461195b498d9474e52d2e102e8b69642369132246f229878a9a049879275e853422c75254609b94296811d5c520ad48735252e121c84b5a1c1c928cc971626870c5a84b1961c2c88bc0951025640961e328ad175e4b1d61a2c90b224cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible19Modes.m3052.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 55 0x999231235223648d90c435326a9122e44d7210d6913c0aba4310b519104656929184b5914c2d536aa10ae85b5a2035883d644c891bca4c2d530d614d0930d4a41d290c4a43529684a7a12a8c4c7aa4a1c1494a8487a122e2a864aba1498c5467251d2a1cd488bc22a19258789bac29865161e49d6528608b3d642c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible19Modes.m3052.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 60 0x26640a9182b694c48831520c5ad31bc8ca8b32d2d16d645c5918d046441195b481d523604ad85427051b294b4b852a216d68734a1d948898222f688e822da5902ae44c891b2a4cad2a680caab45c794348853422c7529460a5a029695276152521494b84b5a4cca256a0ab1990bc0951025640971e26eb0a71949d6529604b1d54c7286ab242c8 ++
      wordBlock 18 12 0x3222cc8ab44c59131e891962475333c91bac89d64c9a848d6244f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible19Modes.m3052.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 58 0x26648c9aa44d7224198907624f12ae90c48831bc8c74a32d2d195b48d814c2d85b5a1c2d883d622f488bda40ab91bca4c2d32aad175a50d214c3586aae4c3529074a431290d4a51829684a7a12a8c51d5c5252a121e848ba12a884b5a1ad48b07642a82ac651958498c5474a8a8664a8b258789bac29865161e4986529604b0d62cf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible19Modes.m3052.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x2664e442d320c8c9aa89074c033306acc488312a0c5ad32d2d23604b696223688d822da5902ae423625c689bab4987928634b1d0a43529474a5a531ea8ca3349d85462a520a94833521cd494884872121e848b212a8870722c1d2ac64c632465611c2c518ca1c2c92a2e4c2a25440961e29c64ca2b45879175e4a5812c35868b22c35928ae4c32⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible19Modes.m3052.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0xb02b6c489b1236c4a9b12b6971a6465592ae666ad9b9369695c832a4456a0664a865474e536a9901e66649999366d71aa196b695c07672d2e90aea744aa11bab192c1abb1326c4cd468b1275e4b1d14a2b66eae9515ab1d11d5c520a9482b520c948335252da1a5721cdc9aa726ae90d6a93c51c2c518caa11db01cd161e498652c35530c9cbab ++
      wordBlock 18 3 0x1995ba52b69712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible19Modes.m3052.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 51 0x1a47569695474e66871aa63700adc1ad72d2e9caca74491a2c498794a2b65641c288728ae971eb0b211c1c47571482b520cd494b66e51a065721c9c873726a29116a5462a065a9196a475a9462c470b13c11c2c4b195467266641a075701ce911ea81d6ac65458792c75531c99baca5342ac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible19Modes.m3052.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨16,
      wordBlock 18 54 0x4a9d12a64528a5a47569696911345b592a19530b59d94676b1ab61706b5cb4ba40ba96d6a64429d94a76b2a01da846ec075b02aec270b12a2c5a850d214c7565641c288a9c65494b66e51c08b721c1c88b726a29518a8196a460a919526314b1959990681d6a075a83d6ac65458792c3566ab19baca5442ac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible19Modes.m3052.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 18 60 0xa4c7aa06645b591c2d4735129184a86546ca530b54daa64479999266d719d94676b1a0766a865aba4701d9c0ad72a2690aea5c5aa076a847aa270a8bc2a918b1336c672b1b294c35a5c7ac2c8458b928704b075487252529a870721c9c9aaa435aa460a91c2c4f0b33292631519c9474a6ae86911e45879261949d6528604b0d59bac6a1829510 ++
      wordBlock 18 3 0x2c0ad711c1c94a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible19Modes.m3052.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨18,
      wordBlock 18 60 0x4a86d1a2b69695c14b711c2911545b591c2d499d946ca66649999368075a03568981a9186a561ab59709c1cb4ba5c5a9d15a81daa2f0ab696c0abb06aec2f0b19cac6ca45c794a2b66aad9bab70a22971eab0d5482a520ad487052521a1a56a1c1c872726aaa460a91c2a4f0a94654632519c94c2a706adca8ba447928604b0d54c326a181cbab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible19Modes.m3052.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨19,
      wordBlock 18 60 0x440b9236049bc5402b51b29901e640b999106656199926ac65ab596ae91c07672d2dcdaaa407a902ea446e94a8a6442a11bab192c0abb12a2c4c9b1b2acdaa468b1261e4a18d2c7450d214a2b533c99aab6a582a719ab1d1482b520cd494a535299b947022dc87372221c8a8726a9ca73a5462a4f1465611c2c6ae85c073b01cd161e45d7a9510 ++
      wordBlock 18 11 0x12af169561a560a99992a637152290ab64eb1a5a17052e9113⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible19Modes.m3052.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨20,
      wordBlock 18 53 0x11a1b4a86d46c9b02b51a2b691d5a5a5a444d1cd4489c199936ad65aba4709c2a11bb01d6c1abb1222c4c9b1bcacdaa458694a2b65641c288a5642cc7547571482b521c1494a53529c87072221c9aaa8196a465a91d6a51dab476c4704b1954632681d5c1aba81d6a11d4a1812c35530c99aac6a181cbab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible19Modes.m3052.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨21,
      wordBlock 18 57 0x12a6449999a4756969516d6499d946ca676519dac6ad85c1ad709c1c5a872d2e9918a744a9d94a76b2ada5b03dac2f0b1b29171e50d21959070a22971ea9c652761521c1494b7022dc870721c9c888722adc9a8a445aa065a9182a465a93c2a5184b195467266641a075a447aa075b132128604a5812c75531c99aac66eb29510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible19Modes.m3052.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨22,
      wordBlock 18 60 0x696869113a968516d6470b51cd4476b1203548d812a1951b2946f2530b59958666499d9468075a0356a461ab596ae91cb4b736aa902ea446e94a8a64429daca8076a918b02aec488b1336cdaa45d694348530d5a96070a22a7194b075494a7022dc888726aaa4f1a94611958498c5474a642b9aba172a2ea0f54587926194b0d59baca5442ccf2 ++
      wordBlock 18 9 0x2c689b1a39a55869565a560a5ab9995b71522c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible19Modes.m3052.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨23,
      wordBlock 18 59 0x12a1b51b251a2b711c1c94aa4456a06645b591c2d4735146ca51d25911e646b59b5c68075a2606a461ab59700cdc270a5c5aa076a8982c67245c794a2ba5c7aacf4475712761518a9482a520ad4833521c94d4a66e51a1a56a1c1c872726aa9116a5462a460a93c2a51dab4754c2a706ae911ea8476c4c84b0d54c3266eb1a86072eaecc72⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible19Modes.m3052.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨24,
      wordBlock 18 60 0xa999a90aba5c692666696969115a90d6a5a548d819958666499993680d5a11d6a461ab59701d9c4a872d2e94a8a64429c2ca80d6ac64ab696c0abb06aec4a8468b1261e4a18d2c7450d214a2b66eada9606a68ea719470711d5c520ada1a57022dc873726aa9518a9466ad1d470b14632530a9c07372a2ea11db01cd161e4b0d54c3272eae9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible19Modes.m3052.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨25,
      wordBlock 18 56 0xb02b6c48da818d46f2668719d9472d2dcdaaa52a2a270b00aec488b12a2c4c9b16a2c6cab36a91a2c498794a2b531d5959070a21cba9a5642cc7547071482b520cd487052529a06568695c870721cdc9aaa8196a460a91d6a4f1b11c11c2c4b195a0756ae85c073a81d6c07345879175e4a1812c7566eb1a8606a682ac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible19Modes.m3052.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨26,
      wordBlock 18 55 0x1a47569696911345b592a196664d9d94676b1aba3709c1c5a8a42baa11bb01d6c1abb1222c4c9b1336c5a8b36a94a2b531d5959070a229590b31d5462a520a9482b521c19b9468695c87072221c9aa726aea065a9196a475a9476c4704b195463266641a075706aea075a8476ac654587928604b0d59aac66eb1cbab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible19Modes.m3052.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨27,
      wordBlock 18 60 0x68199aa74711c1c82b7252e931ea819919184a865427051b29474e52d2d4c2d664619b5c68075aa196a98daa64700adc076a42ba9716a63429d12a847aa2f0b1336c6ca468b1275e4b1d14a2b530d59a2c728ae971e470711d5c4a1c1482b520cd494b6a1c1c872729ce90d6a5462a460a91c11c2ca447ac07345879175e498652c356a182cc72 ++
      wordBlock 18 3 0x1995bb02b592ae⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible19Modes.m3052.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨42,
      wordBlock 18 60 0x84d721d5c89066c8730664819930b69442f61132444cd116b610ae85b5a20f588bda2da590bda4a8992d2e901ea42ba96d6a70b29d12a846eac64b00aec1abb1336cc2ab36a814d505d7829a310b384bab89866428e92aa64cf5a53569515ab1d012d604d7024f109694494b126aa122c84b5a1c1c8a8c62af1928ce1a1ca83d62cf5930caacf5 ++
      wordBlock 18 13 0x2c82ab20aec83288d9a2b64902b6c4a906eaea863066ac251d0abc610d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible19Modes.m3052.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨43,
      wordBlock 18 51 0x2115e8ad6e2b638435ac8c8116b61b5c88bda901ea63429c2cb00ac1bac8587aa86004e5013ac0969444f01232848f0123c8494b126a212ac84b4242a8928ce4ccaa445aa065a9196a475b13c2ccca056a018d010bc044c8116a21a1c872b2911eb1320159010b221aac90a224a2bab1d6cc72⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible19Modes.m3052.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨44,
      wordBlock 18 52 0x86d6c2af1b333419180a46044cd883d623608ad662b61902ae901ea40ba911ba76b2a01db02aec4cd06eb027598587a4cf5aa182cc75b33d412d604d6024f50968043a8126a2121e84ab212d6a435a9518a9182a465a91d6a5190664045a8872b22a1992a2ea0f5ab194159086ab2428892aaeac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible19Modes.m3052.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨45,
      wordBlock 18 56 0x9033a10d68abd2ac1d116a610ae883d62b6191bca902ea63429d12a8076a11eb03d6cdaa06eb027590a1821bac898664a29930d6971eaa180135c04e5013ac093d425a10a3c048c81232848f01252849aa8487a12ae84b521ad4a445aa460a91c044c888bc242f0a447a9cd4b132014d010b222c358b3d642c8ab3d6cc72⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible19Modes.m3052.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨46,
      wordBlock 18 60 0xa806ea435ab076c8c808bd82918880d622f68ad662b61902ae44a8a8076a035ab696c02bb00cec0f6b1b28275912eae1aaba5c7aa860ab0d412d608d6024f00956425610969448ca123c849aa84aa212d084b5a2c1d928ce9116a9182a470a9466ad1db11c2ccca06340195808bc023601132222f092a2e4c2a0534042c890a224aab933cacc72 ++
      wordBlock 18 1 0x21b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible19Modes.m3052.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨47,
      wordBlock 18 60 0xaa18ec2880946027a10abc6a318b21cc26f10a46222368ad8640ab912a24ac9a407a902ea446e9c2ca734a9daca846eac64b00aec076b02aec4c9b1b28151005d781bac09d66161e86aae2c348b3d2a719ab1d0139404eb02358093c425580968448ca123c8494a126aa121c848ba12a884b521ad4a9466ccca08d80454890a224aab933ca9510 ++
      wordBlock 18 4 0xb20ae115ea80784ba9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible19Modes.m3052.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨48,
      wordBlock 18 60 0x9023640adb23c8199386d7220358ad662b6192b264cada76b2a01db00aec075b06aec4a8b1326c6cab1bcacc2a06eb0275910a204babaa182cc7504b50135c04e401394093c425590968425a510ea048ca123c8494a126aa12ac84b522af190aa2a465a91d6a4f1a9476ccca08e824c2aa7352a075a847415900a6821aac8b0d64288933caac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible19Modes.m3052.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨49,
      wordBlock 18 52 0x86d6ec8c8b23c845ad85b5a1cd28ad662b61902ae98d0a734ac07506eb22c75a5c7aa86004e5013ac0969444f0123c048f21252c49a884ab212d084b5a42a8a435aa065a9182a465a91d6c470b332815a806340195808e8029581132045a8872b24a8ba81d442c810d221aac90a224aabab1d6cc72⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible19Modes.m3052.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1270 : BetaIrreducible19Modes.m1270.Ranked models[3]! BetaPrefixes.p33 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1))

theorem span3052 : BetaIrreducible19Modes.m3052.Ranked models[3]! BetaPrefixes.p331 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible19Rows5
