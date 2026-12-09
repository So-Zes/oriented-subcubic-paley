module

public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible18Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible18Rows21

def input0 : Chunk := ⟨8,
      wordBlock 18 60 0x84d821d92876aa2ba48b5922da425e48a41d290d4a5a1316a4c79231ea8cb1b458b92c1d518c54749848da128684aba1cd2888da228088bd22c1d90aa242f692b264c2d933491880462a1288051a254883522ae131084c621b1b88c6094a825b589b5c2ad84c488312a0c54831b28ca8b45b591d944a46146ca876b223608ad662ba1465612958 ++
      wordBlock 18 13 0x976231074c7914b236431029334ab6431bc51d92476a92da451bc54913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible18Modes.m1810.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨10,
      wordBlock 18 60 0x92d6c962e25c48979229414a5ad2a870aba331400c7aa458b91d5c4b1912d6451d25474e5206d4833848da12a8870721c2a888d22a898b0764280928cc9a64299d8aa64319d8ca734620118a849a25288051a254883522ae130084c621b1b8744a1d1588c0223188b4764d1231220c54832d2d2da586d7223608b6964b4b26870ab194a5624a8b ++
      wordBlock 18 11 0x1176651aa61b1390c424b13476a91dad8499a13668764a1daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible18Modes.m1810.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨14,
      wordBlock 18 60 0xa70aa9d92a76aaa485470a92c644b5914676520cd4843521cd494b646b599936aa25c0ae7210dc8737264dca89a446e9d12a81cea4c9a9336a505a9476c4c9b344916ae472b52cad51a25468e64359aaf1703d5cac9a7592a15e45b5926f14b6954daa640b9915e66871a01d700ce901ea42baa035ab696c02bb00cec1ab470b2a0f5a8476c073 ++
      wordBlock 18 8 0xa45991d925244d99126ad71ab64720c9c912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible18Modes.m1810.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨15,
      wordBlock 18 60 0x6a86daa1c6ad71ab64724412636520cd487368695aa64726429cd2a8196a4c8a9402c500b344928804b2b54880522a14cad683d9a8f072329c8f2a7592a15ba857aad6445b5917164634119104765129184b69546ca51bc9901e640b9915e664619b5c6a461c02b700cdcb4ba407a902ea52a295a8a7652ada5b00aec03366642a075b01cec4c8 ++
      wordBlock 18 4 0x4718a9166523414910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible18Modes.m1810.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨16,
      wordBlock 18 58 0x68336956051bc6c036518c54749521c1494b530b5c87072641c9a8a8196a4cdb1401468951a39488b532b5c0f572b26a548a9582a561b052d16d64644119184664129184b695901e640b9991066461a01d680d5a9586a865ab196ad65cb4ba407a902ea42ba94a8a56a29d94a76b2a01da80d6ada5b16a119584b19590aea83d51cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible18Modes.m1810.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨17,
      wordBlock 18 60 0xa92352d64518c54749521c199926ae91c0ad721c1c99272a269cd2a744aa460a9336c0f6b1402cd1245ab926894b2b5468951a394cad703d5c8ca723c1cac9a7592a549a9566a561ab592c549b35291716463411910464611d94476b126f164079991868075a0356a461aa196ad66901ea40ba9daca8075467251d2990ae6ae86a0f5b132198d0 ++
      wordBlock 18 8 0x6ab311d92476a92da4523c1ab5ca764a9daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible18Modes.m1810.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨18,
      wordBlock 18 60 0xa70aa9d92a76aaa488470b54749520cd48706664999936a201aa89721c1c993a734a9d12a7456a470a9322c5004620118a851a2548835222190f6683d9a8f072321c8ca72342915ba5562a548a9526a56145b5917164634129184b69546ca64479991868075a03568475ab19700adc03372d2e94a8a8076a035ab696c033b02aec4a84a5614672 ++
      wordBlock 18 7 0x11c6272e4d1d15476491daa523c1cb5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible18Modes.m1810.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨19,
      wordBlock 18 60 0x7244e9d92a76aaa488458b94749520cd4873642ad99926a991aa896ae91c843a41da911ba93c6ac64b1326c500b334926894a20146895220148835222148a8663499ad46abc5c8ca72349c8f272b26a15ea9522a558a9586ad64464411918473511d94476b126f14a46146f26457999186a461ab61700ce94a8a70b29dacb00cd295851d2ac073 ++
      wordBlock 18 9 0x11d62a419a9d62473491d92476a92da46a871ab64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible18Modes.m1810.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨20,
      wordBlock 18 60 0x72d269d92a92351c2a51d254833521c1495a642b5a870701d5c840721c1c993a44769c64a734aa11ba9416a51db046ec4c9b344918804a20148805222148a8532b598d266b51aaf172329cac9a7592a549a9586ad64466411cd4476511dac4b69546ca68075a03568475c033a52a295a8a76b2a01da80d6ada5b00aec033b06aec4a84b196a075 ++
      wordBlock 18 8 0x475891912474491d9251bc549136ad71ab64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible18Modes.m1810.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨21,
      wordBlock 18 60 0x521c1a1ad6a991aba47022dc840726429cd2a744aa065a9406cd124620126894b2b54689522014888532b590d6683d9a8f0703d9c8c872329c8d0723caa15ba9522a549a9566a560a9586c14b45b591716464411d94476b129184b69546ca64479991866561a91872d2e94a8a56a29caca7652c5a84656129584b1959990681d5c0ab72a2e911e ++
      wordBlock 18 10 0x72c4d1c62682369c624a22295604a40148f05244d4749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible18Modes.m1810.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨22,
      wordBlock 18 60 0x51bc549136ad91c913a764a9daaa9235463151d2599926ae91c992a734aa11ba9336a519b03d6c50045ab9288051a2548805222d4cad703d9c8ca72349cac9a7592a549a9586ad64b052d16d6464411918473511d94476b126f1640799910664619b5c68075a0356a561ab5972d2e901ea40ba94a8a76529daca8076c0ab642b9aba1702aea0f5 ++
      wordBlock 18 7 0x147916ab31caf1a75891d92476a92da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible18Modes.m1810.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨23,
      wordBlock 18 60 0x5244d49ab6ad71c91372d269c2aa764a9daaab0b51c2a4a06d2d6451d254870666499993721c1c993a43daa0f6a91c2a4c8a9416c0f6b1101a8f0703d9c8ca72b269d64a9586ad64b1526cd4a45b591716463411918473511d94476b126f14a4612da566461a01d680d5a11d6ad65ab61700adc033a76b2a035b00aec033b06ad4632a847598d0 ++
      wordBlock 18 7 0x11d62a7189aacca75891d92476a948f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible18Modes.m1810.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨24,
      wordBlock 18 60 0x6ad929d92a76a92d6451d25474e520cd4873642ad91ab686b5aa636a991c843721cdc993a446ea501ab192c5004620118a849a2546895220d488b522a29d64a9522a549a9566a561b052d19104a4612da564079902e645799910664619b5c68075a03568475a9586ac65ab59700cdcb4ba407a902ea52a2a01dab696c1ab465611c2c518cac073 ++
      wordBlock 18 8 0x72e4e9066b044e9166466491d12476491daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible18Modes.m1810.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨25,
      wordBlock 18 60 0x6ab31aaf4a758aad5c473491d92476a9aa1c6ad729d92a92354749520cd487352529494b5256d90ad682b5aba4721cdc990726a2a065b132528805220148a866349aac96abc5c8ca72349cac9a856ea549a9586ad64b35291cd44b695901e640b9915e66d71c033a407a902ea52a295a8a76529dacab696c5a8470b12c6551d29aba1a81d6c073 ++
      wordBlock 18 2 0x4758a9066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible18Modes.m1810.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨26,
      wordBlock 18 60 0xa764aa033b10a51c2a470b5281b521c1a8706a201c8707264dca89a73569d12a7456a065a846ea4cda9416a51db01d6c0f6b046ec4c9b1336cd1246201468951a3948a864359aaf1703d5cac945b592da5536a9901e68075a03568476901ea40ba94a8a56a29caca76529daca8076ada5b00aec033b12a2c5a8b30a92c65642baa075472b1a0f5 ++
      wordBlock 18 5 0x12888683351d9251bc54913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible18Modes.m1810.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨27,
      wordBlock 18 60 0x6ad72a48d470712d64518d948335210d48735252d4c2d72a269cd2a91c2a4cdab192c440b11c2c4cdb1402ccca45ab92cad51a25468e532b5aac96abc5c8d0723c1c8f272b269d64a857ac14b45b59171649bc5901e640b9915e664419918668719b5c68075a0356a461aa1972d2e902ea42baa01db00cd1c2c498c54672a447aa0f5b01cd98d0 ++
      wordBlock 18 6 0xa718aaccd4b236916652441aa1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible18Modes.m1810.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨42,
      wordBlock 18 60 0xa9216c4ad04d9819920664c23640933425ad0a56c45ad1252c495b1264e128684aba12d684bda223488bda2a1c8aa262c1d90bda4a3392a264ac9a41da9c64a81cea4cda93c6a505a9476ac64b1334121e050b4181a0606c2236090742431108d84429120ac483386c6e1d12a7592a15ba857aad64b052e2da5a40ba90aeab696c033a8476c073 ++
      wordBlock 18 9 0x24af1b044ead5c04998491384d9a1d929364a9d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible18Modes.m1810.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨43,
      wordBlock 18 60 0xab570248d124421d6404e8024c8093c048d0123c8494b126424a33a734aa11ea9322a500a9462cd12048b8181b088d8482b84c5a131e8744a2318a7592a15eab592c14b052a019100646022600a46042701122044a886d721d94876b223a08b1962da5909c24b4ba40ba94a8a56a29caca7652ada5b00cec488b12a2c5a80664044c890bc2a075⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible18Modes.m1810.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨44,
      wordBlock 18 60 0x84e8013600952044cd12642122e88bda4ac9a9462c0f6b1326c500048782236090742431090d44236110b6131084c621b1b90c029558a9522a559b052c14a8064602260089c02918109c044a8876b2226088d8223a08b1962da592d2e901ea40ba90aea56a29caca76529daca8076a035ab696c0abb12a2c5a8056a019900a5622a1992a2ea075 ++
      wordBlock 18 7 0x24af1b044e4310049804913849821360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible18Modes.m1810.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨45,
      wordBlock 18 60 0xab69013a40664823a40933445a912340499284a1a12ae8aa262ac98b0762cad92a264ac9a734aa076a847aa470a9336a500a9462c470b1334121e048b8142d088d82431110a4442d84c02130684c4213188744a231890c024d12a75729d64a9526a559a9586ad64b1526cd4a064602270109c21d94876b24270a40ba90aea765022f010bc222f0 ++
      wordBlock 18 15 0x22c8d928c64310ab57044891210049108764a1daa8b6924b499364a9d92a76aaa48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible18Modes.m1810.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨46,
      wordBlock 18 60 0xa764a9daaa922019920664c25481234049938686e1c2a8a86e2a898b0764a33a435a9440a7348241d090d4281b120ac483284c1a131686c6e1d1287456915ba5562a548a9566a561b052c14a8064401918089802270109c22260889c22b598b696427092d2e94a8a8076a035ab696c033b02aec488b12a018d008d8029581132242f092a2ea11d ++
      wordBlock 18 4 0x922049138764a1daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible18Modes.m1810.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨47,
      wordBlock 18 60 0x8b5922da4909da9d9204d9819921132622f48a8722a89928ce4ac9a41da911ba71929cd2a93c6a501a9462ac64b01dac500b3328121c048b8181b088d022360a06e131086c6e231890c029558a857aa548a9586ad64b052ec15bb352819180a4604488112a21d948ad662b618ae864daaa407a902ea52a29dacb00cec0abb12a21c2c92a2ec073 ++
      wordBlock 18 9 0x21d62b044e4310089904843121cc49138499a1d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible18Modes.m1810.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨48,
      wordBlock 18 60 0x8d90499384a021c2a928ce4ac9a734aa11bb01d6c470b1324181a0606c241d090d4281b110b4482b120ca1b1b8744a1d158ac6e2d1d92c6e9d64a9526a561ab592cd4a052a02260109c04488112a21b5c876522260889c223a08ad862ba18b1962da5909c24daaa52a295a8a72b29d94a8076a035ab696c02bb00cec1abb12a2cc2a06642a075 ++
      wordBlock 18 10 0x92bc6c113ab57049138498213908b5924b4904e8018d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible18Modes.m1810.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨49,
      wordBlock 18 60 0x958445ad1234048f21256c499084a122a898b2b64cada435a9cd2a8196a4c8a9462c075b332acd1284c5a1b1b8744a430092c6e915ba9522c14bb056c14a80644022600a4604270112221d94889822b618b1962da5909c24b4ba52a295a8a76529dacab696c0abb1222c4a8b16a019580664023600a56044c81152045a888bc242f092a2eac65 ++
      wordBlock 18 10 0x6200248d1244e136084ea013a004e9024f0095202549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible18Modes.m1810.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨50,
      wordBlock 18 60 0xa764aa48dab69013600664823a40933425481132445a984aba2c1d92b264ccaa734aa11ba9402a501b03dac4cd04878122e050b42236090c44236110b6131084c621b1b88c022318a456e9558a7592a15ba9526a561ab592c14bb056c14a8064602918112221d94876b22ba1a407a902ea42ba9d94a80d6c0abb12a2cdaa115224a8ba83d62b19 ++
      wordBlock 18 8 0x8758a2c8d928c64af1b044e43101244e1d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible18Modes.m1810.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨51,
      wordBlock 18 60 0xa76a819920664c23a40932048d01264e12d68686e1c2a8b0764a33a44769cd2a81daa470a9322a505a9476c470b13c0142d06068241d090b4281b110b4482b84c02131686c6e1d128745623188b476430092c6e9d5ca7592a561ab592c549b35281910089802270109c21dac8ad862ba18b6964270b00cec1ab1132222f090bc24c2aa447aa11d ++
      wordBlock 18 11 0x24b9392c4ead5c0499849138499a1d92876aa4b49a70aa9d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible18Modes.m1810.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨52,
      wordBlock 18 60 0x4d9819920664c2548116b44993870aa22348a8722a898b0764a33a41daa076a9416ac640606c2234088d8241d090d4481a120c8483384c42131886c6e1d1288c0223189344a9d5ca7592a15ba9522a549a9562a561ab59014a80646029181122044a88ad862da592d2e901ea40ba94a8b00cec0abb06aec488b12a2cdaa08d824a8ba8476c073 ++
      wordBlock 18 9 0x2c11390c424b1304998491384d9a1d928ae8e9d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible18Modes.m1810.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨53,
      wordBlock 18 60 0x4e8018d208d9025611152448ca12348494a1256c4990126a2122e84a0212d4870721cd288bd22a1c8abc64280928ce4ac9a71929cd2a8196a445b3328181b088d022360a06c481b120cea549b056c14a8109c04488112a21d9488982227088e822b598b1962da5909c24b4ba407a902ea52a295a8a72b2ada5b00cec488b12a2c5a806642a075 ++
      wordBlock 18 11 0x21d62ab0722acc92bc6ad5c0923612668b592a48d04b501366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible18Modes.m1810.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨54,
      wordBlock 18 60 0x4e8024cd11324499384b5a1c2d90bda4a3392a264ac9a435a9cd5a744aa4cda9416c075b1102c470b1326c4cd048b8181a088d8241d090d4281b110a4442d86c6e1d12874562d1d92c6c14a8089802270109c04488112a21d94876b22260889c223a08b1962da5909c2902ea42ba95a8a76529daca8076ada5b00aec033b06aec4a806642a075 ++
      wordBlock 18 7 0x24af1ab336c1130498049138498012d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible18Modes.m1810.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨55,
      wordBlock 18 60 0x12340494b1256e128684aba12d6870721cd588bda2a1c8aa262ac98b0764a3392a264ac9932b69c64a734aa076a847aa470a9336a500a9462ac64b1102c470b3448122e050b4181b088d02236090c44236110a4442d84c0213108744a2318a857aad64b052c19180898022700a4604270909c24b4ba40ba90aeb00cc18d01132242f0a83d6915e ++
      wordBlock 18 11 0x29c62ab570248d11224448d12108491004d9823660933424f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible18Modes.m1810.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span1810 : BetaIrreducible18Modes.m1810.Ranked models[3]! BetaPrefixes.p331 4 34 :=
  (((((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible18Rows21
