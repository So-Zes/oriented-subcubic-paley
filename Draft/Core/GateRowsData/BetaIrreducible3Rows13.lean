module

public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows13

def input0 : Chunk := ⟨55,
      wordBlock 18 60 0x610024400923448501240ec113052a01858113a61cd290aa24ac9a744aa01da817aa0b5a9162a470a94c2ac64b00aec4a8b132414880a1402910109821a0b8ab464b63a433a9488ab15012c604bd813740930424e91230848d21256e122684ac22cada41da90f6a51029c64a9326a500b1102ccd288ac22c2590ac24a0ba417ac133b33aa4a23 ++
      wordBlock 18 4 0x8ad7018caa73281266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m1332.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨98,
      wordBlock 18 60 0xa76b2a19da9162a518b00aec4c9c407b10eec44af12a8c4ca32035c89832318c8d932374d02d742a8d0ca34689d1ac746f2d1ca9988868655a9107288dcb63a433a9488ab056ad95b1183160ec5b3b2310d058f42606aa25c85872649c99aa7192a4e9c4dd1905e661619a5c682d5a19d6a162905ea43bac12bb14a2cceac82d726b1d04af4173 ++
      wordBlock 18 16 0x72c6eacadc59d999926a2c1aa646ad65ab61705cdc870722c29458a54629d12a74aa9d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m1332.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨99,
      wordBlock 18 60 0xa76b2a076a84cea530ab696cdaac407b1656c80772035c856f2374d02b746f272a85cb63ab152c460b368b2310c9b47416366101a1ad6a101c84072141c85872201c982a41da90f6a51029500a7192a440a91a2a4c1a9402c500b334b1280c4a831300c4d931374c8a03415bd0a03471264179906e66162905ea41ba9c6cb11a323306a14342a0 ++
      wordBlock 18 11 0x29da2c589b1666b044f4113d0c4198a8680d5c868722a29458⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m1332.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨101,
      wordBlock 18 58 0x72c4d998ac8d5290e6a738aa58dc4b99a8b072d2e9cd2ab696c02bb12a2c4e9c595b16d6c80d7402bd02b5a19572d8e9488ab65716ced058d907666e91a8406aa25c840721429440a5402a440a9306a4c9a93a6c440b140312b0c4c031330c4d9320adc8c032689d0c019850682d690eeb33ab20b5d0ac3473266e31a850b338b2751⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m1332.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨105,
      wordBlock 18 60 0xc456f1298c4aa31318d052f42a8d1bc9988866d31caa1ab152c460b368b170ac8c4326d1661019ba4686b5a8406aa25c84072141c88072261c982a43da9500a7192a440a9306a500a9422c11bb1402ccd2c4a0312a0c4c031330c8a032749d046f4280d1c49906e66261a09d6aa66906ea71529c6cb04cec468c827722a0c8cc341336a1429508 ++
      wordBlock 18 13 0x1aa54a742b46a164199a888a5182c113c82374310d1b49c8a8a91c2a530⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m1332.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨106,
      wordBlock 18 60 0x6ae529ce2a9037475166d71a8b06ad65c8a872d2e9cd2ab696c4a8b13a710eec446f1298c4aa316d6c80d72318c8d93402bd02b746f2d1d25a19572d8ead95c583b170ad058d9880682b5a8806aa25c88072261c992a43da9500a93a6a500a9422c500c4ac31300c4d1320adc8a032300d0a034300682d5aa99b33ab22b0d0ac19b8ca5422cce2 ++
      wordBlock 18 2 0xab235998a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m1332.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨108,
      wordBlock 18 60 0xa76b2a076a91c2ac25b00aec033c40bb1318c5c4b2035c89c32374d0ca3474966d31a1956a441ca2372d8eac15ab656c460c5c2b2310d058f4260641d99880686b5a88072161c9927266a9500a9402a508b046ec500b344b1280c4c031344c4d931374d0a034300641799858662619a5c6a161aa99a417ac12bb14a2cd2ac82772771d04ae9508 ++
      wordBlock 18 3 0x1a8706a992902e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m1332.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨112,
      wordBlock 18 60 0x1244e2c8d054a015ad0646019920666828580a46045281232a121684aa21cea8a86e2b5990aa242f6936ab101ec40bb105ec42b710eec456f1310c585b201dc80d72364c8dd34328d1a2746cad1dc414880a44042608682e4b6393097160ec8c4342600932424e91264a1226c4dd222b08b09642b09282f20b5c8ac3412bd05cf42b08b0564a23 ++
      wordBlock 18 12 0xc59981318091c048a88764a1daa8ad722b9cc5ca818ca873281266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m1332.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨113,
      wordBlock 18 60 0x640028801210049031244f4310051a014a8056b4185808dd02571111a2121e8686e1a5c871521c6c8734a22368b0764daac407b105ec41bb115bc595b16d6c80772035c82972133c9a8740add0aa346f20a14029108ab4642609368b2310c9b4413840961425ad12308495b848da128088a022cad90a031280c4a8322808b297413390a8342a0 ++
      wordBlock 18 15 0x21b848768a4ac1c589b1666091c02530114c048a8876ab46a98b1534761061001880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m1332.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨114,
      wordBlock 18 60 0x660825088499a2c0d8b234189806460195b0a2604468113a4454984a622c9d936ab102ec41bb10eec4c632035c8c63402bd00cf40add02d742a8d1a2415088682e426092a864ca5c5b3b170a04bd8138404e9025490961425ad1250e128084ac222808b0b64280c4a831300c8c03411bd0a0222b08aa6642b09282f209dc82d722b0c9ac742b0 ++
      wordBlock 18 4 0x8ae104868122a346a1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m1332.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨115,
      wordBlock 18 60 0xa10045001240e1ce28890343100664844e911524458d8734a1cea876522da590aa24b4bc40bb10adc595b16d6c80d7402bd1ac746f2d1d2414880563428500a440295310b9a1a0b86d322ad18b6564ae19368b160ed058c12c604b9812f604e9024c10932425491254c499284b1a12e68aa262c2dc4c031330c8c03430088ac24ceac82d74133 ++
      wordBlock 18 9 0x21da2063a82530114c346a90662a2d54064002500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m1332.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨116,
      wordBlock 18 60 0x8b2364a13c8234189806668291810cc04508114a045ad84a621a1b871521d94876b2227088bda4270936ab101ec40bb111bc44af115bc4a631328c585b1656c5b5b201dc8c63414bd0ca346f2d1d241488054202910c5c2b231004bd824c1096b448c21250c495b84a0212f688a022c2d90a031280c8c0343008aa672330d04af4133d1c2a2c15 ++
      wordBlock 18 11 0x22a44d1b44247087237114b0610019430942028800a4004913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m1332.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨117,
      wordBlock 18 60 0x8e9028580a260291811420454984b5a1a1b86d721cd2875521d94888da2c9d92a27101ec417b1354c80d72270c8c632374d09c34749052201508056342953109821b4c86e322ad18b65642609368b16cec5c2b4163d098012e60963448d21250c49531256e1226848da128088a0242809286f1300c8c0342808ab862c25d05cf470a9288f2751 ++
      wordBlock 18 13 0x316660662844e1c452c29008b2371676c82374702d1d441858064602374⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m1332.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨118,
      wordBlock 18 60 0x909024d92054a0199a0a46045491252e121e8686e1cd2876b22a1b92b264daac407b102ec41bb1310c4c631328c585b16d6c80772364d02b7414bd0aa3472ad1d24158d0a4421b4c86e322ad1909824aa192b864b639368b16cec8c43416304e1025850963425ad1254c498284a024280c82b72280d046f428088a822ca5c8a83412b8b05642a0 ++
      wordBlock 18 14 0x8768a2b4c8ae3316660632a1cca8b5532015c8d5347610620019828738a2240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m1332.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨119,
      wordBlock 18 60 0x1244e1266871922c8dc44cf208dd0c4015ad0626019180656c23300a2604468114221c54876b2227092a264daac41bb115bc4c631656c5b5b1712c8c6340add052c14880542029108ab46426092a864da2c5c2812f60930425490961425ad1250c498284a0212a084b1a22808aa262cad90a0320adc9a27411bd0a022ca5c8cc3413390a8342a0 ++
      wordBlock 18 10 0x91c048a8876aa1c8d8b153114bd1a841943066082508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m1332.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨120,
      wordBlock 18 60 0xa2602918113a4454984a621cd2876522da590aa3102ec42b71318c4d532035c8c63402bd00cf40add02d746890522015080563442e68682e1b8c8b65642e692b87160ec5b3b170ad058c12f604d1013a409504258d1250c49531256c499284a0212e688a022c2d90a024cd2c4c032300d046f428088ac242b09282f20b5c8ac326b1d1c2b2751 ++
      wordBlock 18 6 0x8764b46a90662a2c0d8b2341918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m1332.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨121,
      wordBlock 18 60 0x1240e1ce28890242409284c152806668233008e90259d10cc045281252e121e86e721c2d8734a1d54889c22af18b6964daac407b102ec446f112bc4ca31616c595b2364c9bc72761d0ca346cad1bcb472ad1d24158d0a44042e686e322ad192b864da2c5b3b2310d058c12c604e90258d096b449538b0b64a1bc4c032300d0c03412bd04ce2c15 ++
      wordBlock 18 13 0x21da28ad322b8c8b593172a0632845618732a2d54c80541840094002840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m1332.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨122,
      wordBlock 18 60 0x8723419430942029001244e2c8dc823418980666823740a260452884a621b9c870562a2392d2f101ec417b112bc585b201dc80d72173c89c32374d09c34689d1cab47490522015080a440426086d32426093097170ad09801344096b449431256c499a8489a123684a02228090a024a1bc4c031364c4dd323008b0972771d04af41738b0564a23 ++
      wordBlock 18 2 0x66aa1daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m1332.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨123,
      wordBlock 18 60 0x8491a2240c59db4751051a0185808dd02858111a044c91252e121e84b5a1a5c8734a1d94876b22c1d92b264ccac407b106ec80772035c89c340add052f4270d0aa34749d1dc4158d0a54e1b4c86e322ad18b656426092d8f16ce04e1025850963425ad1254c49821264a1226848da228090a024a1bc4a0312a0c4dd32280c9dc642a09288f42a0 ++
      wordBlock 18 9 0x21da28ae331626876a818ca8732a2d54066082880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m1332.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨124,
      wordBlock 18 59 0x21da2122a21cca0620019820a2004913889022a818b2364240054a0199a114a2121e871b21d948a86f101ec40bb106ec43bb1318c585b201dc80d74033d1a2746b10522029108682e426092a864ca5c583b16cec8c4012f604e1013a4093242585096b4498212648499a84a0212a090a024a1bc8a0222b090ac24a0bc82d7412b8b05742a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m1332.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨125,
      wordBlock 18 60 0x499818400640025001244e1c25889022c8dc499b43100616025590a16044e91232a1a1b872b61cd2873aa2c1d90aa24cadc407b105ec42b71656c80772035d00af40add1a2414880a1402910109821a0b8ab46426092d8e4c25c583b16cec9b47426004b1824c1093a448c28489a1236c4ac31300c8c03430088ac242b09282f20b5d04ce4a23 ++
      wordBlock 18 6 0xc599818ea094c048a88ad722c54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m1332.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨140,
      wordBlock 18 60 0x473a8ab945199b476132c4c9792290d4aa1b2ae7119184a1c129184b591467651dc5482b525cd4daac40bb105ec43bb112bc4aa31318c80d7215bc89832364c8dd342a8d1a2746b1252209a0b298592d955309716cec8c434163d0980963632c6d16764b0b71364254a0c5283282d16164616127714a16320b5d04af42b025838ca23458392c15 ++
      wordBlock 18 1 0xcac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m1332.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨141,
      wordBlock 18 60 0xd1aa746a125200962626e10c4804589b1226d0c4094a8290d4a530312a11868521a3101ec417b106ec5c4b2035c8297215bd02b4a6d14995929104b1514c255368b26d125400963626e90a50029614a5ad31400c7123286d16764610128405210148505216312a0c4c031330c4d932280d056f4300459591858471512771c8cc0ca234a14342a0 ++
      wordBlock 18 3 0xc5614768b235c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m1332.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨142,
      wordBlock 18 60 0x463291da24b5312d5c32a8746a1252012c0d2aa84aba4312a0ca33459b9195b4a56d2da5518d946f2521a310adc4a631318c4d732035d00af40add1a2746b1252209b0b31e894da2c5b389500258d8a40d290b4a50029614c50032c6d16364610128404b0b54840c4a8312b0c4c031344c8c0342803282d1c6cc827720b5c8ac095084583b42a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m1332.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨143,
      wordBlock 18 60 0x4652f2153d1d84cb1351d4712e6d1d44aae12ae90c488312a0cb33464412da5521c1494bc42b71712d00af40add0aa34689d1ac746ca252212d544b6554ce25368b16ced058c9500258d89ba429034a42d29400a58d3140118404a1012c2d5214312b0c4c031330c8c03430031e28ca0b459591850c82d72330d04cf433026e31160e4a1432751 ++
      wordBlock 18 7 0x118ca466289b33473891da2c4358ab94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m1332.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨144,
      wordBlock 18 60 0xd1bc4ab9429214ca1332c4f208d294c0c48831ea8cb334656d4c2dc4277112bc456f1298c4c632318d0ca346f225220970a26c2d1d4c49b4529104b657170ac9b449500290b4a500294a0c5003286d16764610128404b0b5481b5210148505250d495bc4a031344c8a034280d0c034712258589b9c31420c528c82772330d04af4330254212850 ++
      wordBlock 18 2 0x51b45199a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m1332.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨145,
      wordBlock 18 60 0xc8237415325e489b1b29074aba43122116d64a1c12da5518db111bc4a631318c5b5b201dc80d72173c89832270d1a27474925220978a45b3926d14a54d2d544b6554c25533894da2c5b3b4163d09809500258d8a50031400c7923286d1676471911d645216149435254f1280c4d132280d046f428031e28cb0b461612771c8274950826e30ca23 ++
      wordBlock 18 8 0x31384c561466291da251b44cae12ae311943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m1332.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨146,
      wordBlock 18 60 0x2ad311da24666b10d632b87235425200ab8c31200c58531e0895182ae90c4a8316352d64521a3102ec41bb111bc4c63211bc8c632364d1d24978a26d30cb6345b392d955338b16cec8c40a42d294a0a58529634c7923286ccb1b461011d6449d2528404b0b54813521031280c4a832280d0a00961626e70c528471b322a0d04ad27514b05742a0 ++
      wordBlock 18 2 0x3158518ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m1332.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨147,
      wordBlock 18 60 0x4768b46a132c4d1666c823741132ae90c488312a0cb334644119184656f115bc4c631656c5b5b40add1a2746f2252209b4c31e8926564a4412c545368b170ac9b44950026e90a50029420a585296b4c50032c6d16764610127494a10148405214149435256f1280c4a8320adc8a032689d056f4280314211850471b3209dc8cc095084a14342a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m1332.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨148,
      wordBlock 18 60 0x32b84a4852ae312c0d51d47475125e48ab592ae90c4a8328cd16d64656d2da5518d9482bc42b7111bc4a631318c5b5b2035c8c63402bd02b742a8d1a2746b1d1bc8948831e8929534b5512d955338b16ced058c9500258d89ba429034a42d29400a58d314012c2d5250d49535256f1280c82b72280d0a00ca0bc827720b5c8ac0950825839160e ++
      wordBlock 18 3 0x1198a476891d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m1332.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1332 : BetaIrreducible3Modes.m1332.Ranked models[3]! BetaPrefixes.p331 33 63 :=
  (((((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows13
