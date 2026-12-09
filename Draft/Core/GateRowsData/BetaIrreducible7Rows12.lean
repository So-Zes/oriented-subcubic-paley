module

public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible7Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible7Rows12

def input0 : Chunk := ⟨348,
      wordBlock 18 60 0xd4527514bd458f554cd5d84bdaa340ccd9033644ce9023a469362e4d9993c60540cd5244549d15676560cd601d59d256d5ccca173300ccd933481cdd875113d640f608dd9d276902da468b41e376b0e0354c565381d540ad6035588d562745a0d7391ad5aa4b63639e5537495656d5d645b0b56d64d456f60adcc2a7611ad8a17668d356b33159 ++
      wordBlock 18 15 0x361634c585382dccab75310ccc60b7952f648e5a53a648ed94545655d4c5b58f3912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible7Modes.m2784.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨349,
      wordBlock 18 60 0x36c0cdb9439c08e9023ac6d32664d8b936464e0b93a66541d15274559d9584658075615c5ad316b5ccc5873702cdd875113d4c4f5481d5c43608dd856f648dd9d276902da46b6b4c2e468d1ac350b8e0354c565502b580d56074589d0b79236e90e5ad39e48eba4cdc4b515cd4d8f5364d82b763642d0b93846cc2a75303d9a34ba1e4e07b3159 ++
      wordBlock 18 13 0xb79539e955b4c56d733149cd527514cd552763632dea8d63635c40da33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible7Modes.m2784.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x8ad921c8d8ab5a4a6629a24cb0345919491a5344a1274869922c2b8b21495ad25e549b942ac6caba4310b4c42e316b5181d4656d26f14a56d2d63519d947495252e1c2d8734a22f68a86e2da590bda4daa25b389ace29b44cb6345b3929954b6554da292d8e4d63258d92c2d250b89a1e298d526354a0754c2b8687a4233930aca7955358e1ace ++
      wordBlock 18 17 0xab4c31b451da251b461da28ad30c4a931a25191a4744946c951bc61d92876aa22748a9922b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible7Modes.m1326.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0x53440a4352ae90c4a831ea8cb4b498d92c1d51bca1c2d889822a1e908ae4b4b930b4954c25a2096ce26b38cb6345b391d4c4b4412d958b656426090d8e4b6325400963626e90a42d29400c50031c40cb1b459c11840461191c604a101484084a0212f688a022ca890a0095ac25c409a1e460792670519c21a1e872a22235932a0a710531821ace ++
      wordBlock 18 2 0x466494900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible7Modes.m1326.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0x292352900524014910889024cd1250789b1a29074ab612ae90c7aa32b291d5c4b5652d64518d546ca51d254daa8487a22708ad662d6192a264ac9932a64daa25338968825b3916ce49e552910535854da286b2a1b4c90980963626e90a5ad32c69167446119284052102123684a024280250b89710298d5181e499c1467090bc8a71032e8a2cd1 ++
      wordBlock 18 7 0xc6a851b262b5c32d852d948b6524b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible7Modes.m1326.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 59 0x9792290d4ab61498d92d64518d9482b5252e121e870b62a608ad662b618b6964ac9932b4968825b38c7a232d8d16ce475312d104b6562d95929824b6325400963629400a5ad31400cb18459c118404611928404b0b5481b52102128088a022ca890a024a1b256b09b182ac60c42b460792670519c21ca8888d642f2932a0a710531821a88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible7Modes.m1326.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0x252009ba2292161a6092a00941e25e48aba4310ccc636458b91910464611dac4b591482b8686e1cd2876521dac8ad662b618b5864a3392b264ca9936a8948825b389b4c45b3927954a3452910535854da286b2a4a6092d8c950029400a5ad31400c50332c6916764610127494a101481b52101495b8aa209b182ac60c42b498d5295992a20a795 ++
      wordBlock 18 5 0x148d18764a2a704b6522d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible7Modes.m1326.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x5244a1266869922a808b0ae2c85250acab612ae90c488312a119184656d28704b695494b86d721c2b872b61cd2888ce22368a86e2a608abc642f6252209ace2ac40cb634a34529104b6554da28ab464a6092d8e4d6325400a50031400c50332c6118404a1012c2d5210212368aa224cd226c60ab18310ad2959530ae1a1e908ce4c2b5358e1a88 ++
      wordBlock 18 13 0x223942ad311da2313251daa8a9c22b5c8ad90948029220a489464014902⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible7Modes.m1326.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0x7240dc913a519aa485a9226a4a9b111acd03458b91c2d4a56d2d63519d94749520cd90ad646a99992666559a1e681d1aa666ae91c033702a5c0ad72d2e901ea446e9cd2a744aa01da81d2a11bab696c02bb01dac0f1b1326ccca49b452d9566d31cb63ab44ead95b36892c2d641d99a666a2169074a511acd13498d5281d530ad4d636a65694ce ++
      wordBlock 18 12 0x51b4599026a912ac8d464691d92476a9ab5c720ce9daa459199a46⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible7Modes.m1326.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0x72409c91272d6eacadb006d182e47441281e4b07546ca51bc94c2d668799b94681d9aa666ae91c02b700cdc88872d2e911ba56b29d18a81d2a076a91c2ad18ab696c02bb03dac470b12a11d4c4a4412d1066d31cb63a433a9488ab6551636461011c604a1012c2d52101984666999a880722029444a5402a440b046ec500b3441181e499c14c60 ++
      wordBlock 18 7 0x1c14b6ae52a0d647101491053101a888⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible7Modes.m1326.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨16,
      wordBlock 18 60 0xa96b6c51b458b91918474414635520ad4c2d6407998a868075a1a5702a5c1ad72d2e90d6a76b2a076a9462ada5b03c6c42bb11c2c4c9b32a11d4c49e5529104b655a91072d8e9488ab6551636461011c604759128404b0b548405256d9076661019a60682b5a8816aa21aa89722029444a54029c64a9102c500b344126356a981ca885318294ce ++
      wordBlock 18 2 0x471014913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible7Modes.m1326.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 18 60 0xb3346cd0245c41182e4a079463551d254daa6407998a8664619b9468075a03568695ab596ae91c076702a5c0ad72a269d12a76529daca8076a035ab192c076b03c6c4c9b133accca49b45271049e554660535854da266d31a1956a442cda2458d9167446101284052101907666119988066e91a1ad6a201c8807264a9446460792635499c294ce ++
      wordBlock 18 14 0x51b46c481476aacca9b3325cb61a732aad94524419ba272c6a9066a9206aca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible7Modes.m1326.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨18,
      wordBlock 18 59 0x11daaa51811710463591c2d536a991aa646b5a1a5700adc033a446a911ba5462ada5b10aec4a8b132516ce49c4128d14a4412d9551981c1a2a5222ad13ab656c460459c118404a1012c2d52101984666981a0ad686b5a8816a215aa886aa25c992a51029500a9102c11bb140ecd134607926704a0754670530adaa605358d9a886a655ca60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible7Modes.m1326.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨19,
      wordBlock 18 60 0x46461195b4a1c1482b521c14daa66879a074681d9ab596ad85aba4700adc033722a1ca7072d2e901ea446e91aca54629cd2a76b2a074a83daa11bab192c033b10aec4a8b1326ccca4a3452910535854da266d31a910a433a9488b1182cda2461012840521019074662019a666a205aa89a51029500a7192a440a9402c11bb140d91ac45d31ca60 ++
      wordBlock 18 9 0x11daa66e49a1946ae52ad9449d32c51bb33451910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible7Modes.m1326.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨20,
      wordBlock 18 60 0x5244d9ba2474411dac499d1283551d2548335252d4d4b536a991aa646b59992680d5a81d6ad65aba4700adc033a446a911ba52a29518a56b29cd2a76b2a01da80d6a470a9462c02bb11c2c48849b452d10a52211674471811d6449d252c2d5206d9ba4686b5a885a51129c64a9102c11bb1102c500b344d281d45d314c606a655cba2ab442cc60 ++
      wordBlock 18 8 0x46329190247461cb61a432a9cca471014903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible7Modes.m1326.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨21,
      wordBlock 18 60 0xa96b6acadb146d182e463591910474412636499d92c1d518d9482b520cd4c2d6ad85c9aa729c1cb4ba546295aca7462a470ab696c42bb12a2c4c945b391d4c4a4412d106a441cb63a5222ad95458d916764718128404b0b5481b521019846662019a606a201a8816aa21aa89722029440a51129c64a9102c500b3441181e499c12c60531819a88 ++
      wordBlock 18 10 0x666a99a1bb13c51c405244dcb1ba51d2a485a9236a4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible7Modes.m1326.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨22,
      wordBlock 18 60 0xb3345162e464612674520ad901e66e51c0a9706b5ca7072d2e901ea54629cd2a76529daca8076a035b03c6c42bb11c2c4a8b1326cdaa49e5528d14a4414d61536899b4c68655a910a5222c460458d91674461011d6449d252840521019076662019a60682a5a1ad6a205aa88a511a9500a7192a440a9402c503b344926356a981ca6072e8a94ce ++
      wordBlock 18 4 0x476a99b92ab652c51b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible7Modes.m1326.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨23,
      wordBlock 18 60 0xa7112cd0345c4118d6518d94749662a1a01d680d5a1a56a075aa64700adc033721c1c888a446a911ba734a9d12a744e9daca8076a035a846eac64ab696c02b45b3926d149c4129105198198886a442ad95b368916744610127494a1012c2d5206d4840661019a64682b5a8806aa25c880b046acd12b344d181e499c14670530ad174c5358da995 ++
      wordBlock 18 9 0x29d02a76891daa72d8690ca5244d9ba26a235c913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible7Modes.m1326.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨24,
      wordBlock 18 59 0x11d92476a919184a1c12d63521c19a1e681d1ab596ae91c02b700cdc0ad72d2e901ea46b29518a744ea076a846ea470ab696c42bb11c2c4a8b132528d14a4412d9566d31c1a2a433a9488ab656c4604610128404b0b5481b521019076662019a66682b5a8856aa21aa89a41d29440a9102c503b344d4c2b646b1c1aa5358d9a886a655ca60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible7Modes.m1326.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨25,
      wordBlock 18 60 0xa9216a48dab2b6c01bb34091d10499d12c1d51bc94749530b5902e646519a1e681d1a0766ad65aba4700adc03372a25cb4ba407a902ea446e9518a56b29ca8a734aa074a83daa11bb00aec470b1222c4a8b32a2ccca49b452d1053585cb63a5222cda2459d11c604b0b59a66a51029500a9402c440b1402cd10a7442ac6045d31cba2ab442cc60 ++
      wordBlock 18 19 0x117aa49911ca4645e491d18476a99b1ab12b5ab94a73291c4049d312c4051c494c40534419a466ad25cb5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible7Modes.m1326.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨26,
      wordBlock 18 60 0x7058d1c405240d491364199162e476b14749520cd4d4b646a991ad66649a03568565a1a56a075c0a9a407a911aa446e94a8a734a9d18a8076a11ba91c2c02bb03c6c470b132516ce475312d107068a9488b368916364718127495256d9076686b5a885a51129500a7192a500b046ac440b1402cd13498d5281d4b1814c606a65694ceab442cc60 ++
      wordBlock 18 2 0x464091d18⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible7Modes.m1326.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨27,
      wordBlock 18 60 0x460b926604a079463551b294749664619a1e66e51a01d68565a9186a999aba4700cdc0a9702b5c1ad72221c8a872d2e901ea435a911ba50baa01da81d2a076b00aec076b03c6c0f649b45271049e554660662219b4c68655ca6672d8d163646101284052101907666119988066999a88072201c992a5119181e498d52670519c191aca83c694ce ++
      wordBlock 18 18 0xb169546d172c4ec48145e4946c9666aa95adb12a54761a86554910a4192a485a9236a4adb044d1710⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible7Modes.m1326.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨42,
      wordBlock 18 60 0x53d8248d0a21449031244e12448b2162c8da9216adadb340c13ac056b422f608e9025610a56c45ad123c8494b126aa12d686d721cad8734a22338b6964b4b9332a4daaa446a911ba46b2942ea734a9d13a8076a074ab696c02bb01dac0f1b13262d959358e4da2a834412f6a41d29446b046acd138687a4233930aea0f105338299510d8e1ace ++
      wordBlock 18 13 0x44818768ac481089d044a9876aa22748ad72a41db12a69cca049181266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible7Modes.m1326.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨43,
      wordBlock 18 60 0x4e88254c0a20049108ab3a2c8da92342270112a045ad86b5a1b5c88bda2c1d932224cada40ba9ca8a81d2a0f6a91c2ada5b00aec470b12a2cca80522018ce08e5428d6872222d9590e8a4b63a433a9488ab65413a484a0222808b2a242809286e9440a51129c60a7192a440b1102c500b344018d608e9442f28687a2235908ce4ca8ab442cc60 ++
      wordBlock 18 1 0x22b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible7Modes.m1326.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨44,
      wordBlock 18 60 0x8d701260095304913849021a808aa00195b089c04270112a045ad908d64ac9930b6901ea40ba90d6a72a29daca8076a470ab462ada5b03c6c42bb12a2c4c9b32a0239510e962ad18b6564b6304d9013a4096b4495b84a0222858aa2242809286e9076a51129446a71829c64a9102c440b140ecd10888d64ca8a744014ce0a3461a88ab442cc60 ++
      wordBlock 18 2 0xb03441318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible7Modes.m1326.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨45,
      wordBlock 18 60 0x610019000923428400a4004300121004910124624240a519aa481a9236a4adb3346cd1a056b4227008bd825a5116b6121e86d721cd2876521dac889c22b5992a264ca9a40ba90d6a76b2a01da80d6ac64b01dac0f1b13242910109821aca909824ba29368812f6096b448d21264a128088a024280a511a9c640635a42f292b2814ce10e8a2cd1 ++
      wordBlock 18 14 0x8768a2b4c876aa221e8ad722b648ae929d1aa8696c4a98b6524b61ab65013a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible7Modes.m1326.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨46,
      wordBlock 18 60 0x1240e1246869822a80a51c014a806460195b066542260089c044a884b5a1c2b870b61cd288bda4a339332a911aa446e94a8a744ea01da80d6a11ba9182a470a93c6ada5b00cec42bb11c2c4a8b36a8154b0633842608ab462d9590e8a4a609358ead13ab65412f61234a128088a022a8890a029440a9102c11ab1102cd131152e4c2b0a6561a88 ++
      wordBlock 18 5 0x2a1a5a432813a20640048d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible7Modes.m1326.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨47,
      wordBlock 18 60 0x1240c4913849121a8092a029064a5182ccd104e5014a806460195b08e9028f1112a212d686b5a1cd2876b222f68a87a42f6932a6911ba46b294a8a744aa074a81daa0f6a846ea460b00aec42bb11c2c4a8b1326cccab36a814880a4424a6092d8e4ba2a433acda28aa222a898b2a69074a5102a440b1400454b8687a423310d8e1a8886b3a2cd1 ++
      wordBlock 18 11 0x2224408d7023948b65012660640024800922028400a2002900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible7Modes.m1326.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨48,
      wordBlock 18 60 0x849829474a92341995089c048f286d721c2d8734a1d948abc6423593222911aa446e9518a72a29cd2a8076a470b00aec0cab11c2c4a8b32a014881098043a586b2a1c888b65642609358c1364096b4495b84a0222808aa262ac98b2a62cad90a029444a54029c64a9102a500b046ec440b1402cd13056b2223592b2a4ca8ab1802995ab442cc60 ++
      wordBlock 18 6 0xa432812600953028851244e1240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible7Modes.m1326.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨49,
      wordBlock 18 60 0x1244e124686a022a80089c044a88487a12d6870b62c1d928ce4ac9a72a2a470a93c6a518b10aec470b1326cca8063382395109822ad18b6564b63a5222ad9504e9025491264a123684a02228088a162a8890a024a1ba51029444a71829c64a9102c440b140ecd10056b018d610bca1ca8888d642f2932a2ac600553028d110e8a1a88ab442cc60 ++
      wordBlock 18 4 0x66a8235c04e88254c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible7Modes.m1326.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span2784 : BetaIrreducible7Modes.m2784.Ranked models[3]! BetaPrefixes.p331 134 136 :=
  ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1))

theorem span1326 : BetaIrreducible7Modes.m1326.Ranked models[3]! BetaPrefixes.p331 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible7Rows12
