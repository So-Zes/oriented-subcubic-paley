module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible19Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible19Rows4

def input0 : Chunk := ⟨320,
      wordBlock 18 60 0x1b337322ecd8bb651d0f6883daa14e9054c915b4456f11640c5d941891063a41911465ad1a46a5274980766244993375631d5b475903d644f6902da46832ce0d34630868f0ca528c9534660859986b3aa9d4a3054f18caba5a3396a125ad196bc66a849b21732aecda1b36aecdc0b5113193365284d4a1039a28e8a6628cd440f6105d8a33671a ++
      wordBlock 18 4 0x1b4773236ce448651d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible19Modes.m3214.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨321,
      wordBlock 18 60 0x95a2432d61b336608d0cbd833061532469021ad306b5c9807664859923666ca9b0b73716ce40b5274d52075631d5a2756f1d80776244d8d936712da40b691a0d34438628c21a32ce953466085d4d30635c1a32a322e968d25a8196b465af1988726c1d9b2373166ccabb36aecdc183366193363286948d33306ccd9854d18e8a73086d8d33671a ++
      wordBlock 18 3 0x3d021b4086d1a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible19Modes.m3214.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨336,
      wordBlock 18 57 0xeda5cd998bda239e4952445656d5993589116b4cd41cf5481d5a27648dd94176712da46b6b5c2e688d4d1370d0e1053965530464e689596358d333aa9d4d30b7a22dea8d431368d0db0336e4ce7024d8b936464dd99382a561cd5c445b5333166d444f5681d8237635c2d0a4d6313a87156315610d681ad8474ba293986b3086⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible19Modes.m3214.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨337,
      wordBlock 18 60 0xd6a10b6362e408d03336e90dd943a468ea8c3ad30eba44dd395244549d1595b575915d945891169025ad33302ecdc5b3902d41cf60add9217648dd9b2b6712dad70b106370d0e5953a8b0ebac5410d596358d316862d4d30b62e368d0db944d8b936464d9993766599096d4ccc59b3706cdd9b608d4f18958435a10b336639c6b3106d8217671a ++
      wordBlock 18 7 0xec853b234ea843b0733066cd99b514b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible19Modes.m3214.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨338,
      wordBlock 18 60 0x5652f3b012c0b8b71136e90dd943aa30eba44dd255244549d157495656d5d94580756244cc0bb3b61d540756d1d644f601dd9217648d2d444d10335864ebac4e8a5561955d655963581173aa9d4a335511d5c64b7012ec04d431368c4db134d8b937615b07736aecdc073761d444f608d2d404d63135c455631cc2bb57112e8a55c74d420f628c ++
      wordBlock 18 9 0x163ac54e53606537690eda53b6b562642da18ec1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible19Modes.m3214.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨339,
      wordBlock 18 56 0x35a04da814f40b3066cd998bb612f688bdaa37650eb4c3ae9132464c999390255d255d94d52075689d5b47601dd9217648dd9c4b695a358655cf458d3168625a58b39622dc18b7a22dea8d431368c4db9439075362e4d91937624f1096d4cccabb608d2d0a4bba135e453d625a10b32862e8a4d5914e189675acc41b6085⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible19Modes.m3214.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨340,
      wordBlock 18 60 0x3b694b6812ea04da834dea96d052d8c8bda22f6a8e7923a06932464c999367655d25599359b296c62cd2a75501d644f66ca2d444b9a22eaa4e1053965530464f1c957595a18b3aa9d5444b62a2ec04da3336c0cdb1336e4ce7024d8a936464dd85382a560cf3681cdaa75113d5c04d7114f18b3306d5c47611d35444e61a4e18b5083d8417671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible19Modes.m3214.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨341,
      wordBlock 18 56 0x35a0736662f688dd943ae91574955e456244cd2a73501d41cf5234d49d35689d5bc75913da568b9a23440cdc343a8b1634c5a58b3046ceaa75511d5c64b7a22dea8bb0135c04da3436c4cdb944d8b936464d9995833561cd694a5b0716c445b5333166cdc073766d8d70b5a935e453d625610d695accd9b674a356475083⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible19Modes.m3214.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨342,
      wordBlock 18 55 0xbda22f6a8dd943aa30eb4c3ae91574955e455993576516244cdc4b56f1d5d27648dd941767122e688d10358115634cce58b528c2d8a8b7a2368ccdb1339474e7024d8a937624e0a95833571133702cdd8b5113d8234bba135e453d6259d29681ad4a13611dd8a13674a2eea4d5913986939625986b5103d8417671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible19Modes.m3214.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨343,
      wordBlock 18 60 0x2ec44d68136a10ea844f4095a745b40b3316d458cb4a92dc58bb6137650e48d3a468ea8c3ae9132664dd253b61549d1574958911691acd2a73716ced87515bd644f648dda40b6a8c2c418b51155d6560455a18b3aa9d4a3355112ec04db0336c4cdb944d91937615b1173681d8234d50135c4538424f18b3306d5c453862571d33106d8217671a ++
      wordBlock 18 8 0x3b234da8c37690edadcdb5b3b492da04b6a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible19Modes.m3214.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨344,
      wordBlock 18 60 0x58b30d68136a0d39aa58d70bda22f6a8dd943ae91574955e455d945b0b75501d640f5913d9217648dda568b9a2358653a29558655cf458d316962ce58b3aa9d4d3355112d684b7012de88b7aa2ec04da3136c0cdb9439075362e4dd89694a5b0756d4ccdabb3701cdd8b608d2d0a4d501358c4d711558c5674acc2bb5711d9d28ba294e58b5083 ++
      wordBlock 18 2 0x54e51534c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible19Modes.m3214.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨345,
      wordBlock 18 59 0x336762f0cb3066cd99b651d2f688bdaa37650eb4c3ae9132464c999574959b2b3266cdc5b6505da568b9a23440ce105573d1634c5a18b534c2d684b62a2dc18b7a2368ccdb0336c4cdb9439074e51d4d8a936464dd89382a5b0756d4ccdc1b3762d444cd7914e1093d625a10b3306d9d28bba935644e61a4e189661a59d6b5103d8417671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible19Modes.m3214.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨346,
      wordBlock 18 60 0x2f688bdaa39e495244549d157495664d6244cd2a75073d49d35501d5a276244d9417691a2e688d103370d0e10539654ea2c4c11939a255d65634cceaa7534cd544757592de88b7aa2ec04da3436c0cdb1336e4ce7024d8b936464dd99382a561cd6c1d5b5333166cda0736a9d444f570135404d7113a87158435a06b57113986b5083d8417671a ++
      wordBlock 18 3 0xeda52ea04b636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible19Modes.m3214.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨347,
      wordBlock 18 60 0x3b6973549cc19b3561cd91b3666d452cbb612f688bdaa37650e6ca3aa30eacc3ad30eba455d25579158913302eced875033d41cf515bd48d356f1d5d2760add9217648ddaa30b9a2370d0ea2c5410d604558d3350432d684b62e368d0db944dd9958735a5296c455b5333766d8234b5a935e44ea1c4f589584359d29695accd9b5284d8a33675a ++
      wordBlock 18 1 0x36065⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible19Modes.m3214.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨348,
      wordBlock 18 60 0xcc8db54895841569a24de8937aa4e6a96d052f688bdaa340ccdba437650ea8c3ae913da2540cd5244549d159035664d6244cdc4b5481d5a2756d1d5bc75913d92376505daa30b9a238414e5954e6893c3258114b7022de88b7aa350c4db0336c4d362e4e0a958335711332aecda1b5113d8234d631d847762842e8a4e61a5986b5103d8417671a ++
      wordBlock 18 2 0x54e516792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible19Modes.m3214.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨349,
      wordBlock 18 60 0xd6a04b90235204d6d13a468eb4c4dd395244549d156d15656d5d64589116b4c5b1935073d52075689d89136485d923766cad9c4b6902dad70b10635344d619370d130464e8a550435658d634c5a18b3aa9d4d30d431368d0e41d39c09362e4d9193766560cd66425b1116d4cccabb608dd8d70b429558c558435a10b30ae2e8a4e71acc21b6085 ++
      wordBlock 18 9 0xec853b234d6892da18ba8135a04da813b0773666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible19Modes.m3214.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x90b224aab92d8e4c3226e509ba429074a42d290d4a50029460a5a5296b4c50031e48c7aa328cccb1b458b91636461011c64475711d6449d252840520ad48405252d495b8487a122e84a0212a884b5a12f688a022af18b07642a89286e4cd22964548635258a128e84b30c510461811c7488a222ad1258789bac49d652c35928ae4cf2294421288 ++
      wordBlock 18 26 0x26d70aba149bc54daa936a894882564096ce25c789b4c29b44cb6332e8d16ce45d39175e4a44129604b1d52d95530c94da28b3562cf58b6564260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible19Modes.m1270.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0x72aadcba372eae9488ab1d6ad15b318acda2458b91636475711d6449d2527614b075481b520ad483352101495b641d99840662019b9466e91a1a56a101a8806aa25c87072221c992726aa9518a7192a440a9182a4c9a93c6c11bb1102c500b332aa51546181988868655aaa9a411a90cea71d2c5104587928604b0d59bac6a182ccf252182a510 ++
      wordBlock 18 28 0xa9685c9037246dc043536a9a0756ad65cb4ba8476c02b45999187047111aa81b044d174e45d79261949b4529604b6554c32531894da266ab19b4c728adca63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible19Modes.m1270.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 18 60 0xab1d6acd5ab456cc62b368812d604d7013a404eb024c9093c425590969448ca1234848f21252c495b1264849aa8487a123684a0212a884b5a12f688a022a898abc62c1d8b0b62cad90a0242a8a41da9c64a9102a470a9326a500b046ec440b11c2cccab344812cc1258a22888aaa69046a433a9c748b0d64a2b933ca951004b3825951268aa510 ++
      wordBlock 18 28 0xa841418d00a4621b5c8ad66901ea40ba9dac8aa0690660552015900a34029100a58029a0109821a2c86ab21acc86d321bac8b3d6426090b224aab92d8e4da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible19Modes.m1270.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 18 60 0x662019a6466e51a1a56a1c1a8806aa25c840721c1c888722a290d6a54629c64a9102a4c9a93c6a500a9462c11bb1102c470b1402cccab334acd12c4a031310c4c63135cc82b72280c8c032749c9d87414bd056f4280d0aa347127218ea4d0a9457128ec4d21904668655aaa9a411a90cea71d2c510c8a234163d1c699bacb33cb27597268b1288 ++
      wordBlock 18 13 0x19b5cb36ab26f1c9a059b4c72eaeacf5ab656cda2c5c7b174ec5d7b26d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible19Modes.m1270.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 18 60 0x92d8e4da2c587b168ec5b3b171ec5d3b271104b5812f604e5013a40932424f10956425a5096b448ca123c8494b1264849aa8487a122e848da22808aa262ac98abc62c1d8b2b64a33c4a031300c4d731364c82b72280c8c632689c9d272761d052f47121258a2aa98ab472085c8a232310d040f471a90a224a2bc9d64134c0934425951258f1288 ++
      wordBlock 18 23 0x15a8868722da5c457b40ab8b23741130522015100552015900a44029600a6804260868b21a8c86ab21acc86eb22cf58b6564aab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible19Modes.m1270.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 18 60 0xd09809518258d89b9426e90a41d290d4a5a5296b4c50031ea8ca3332c6d162e459d91c6447571274949d8528404a1c1482b52101494bc4a031300c4d7320adc8a032318c9a272761d046f414bd0aa34300d1c48a5915218d4962c4a38c51031c68c7a2461811d4cc82174103d1c689510258789bac328ad161e49d652c35296554860c4a23134c ++
      wordBlock 18 13 0xaba1d09c11c4425b389a2c29b4529104a5812c754b6554cf25368b171e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible19Modes.m1270.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 18 60 0x970b25c34972b2623498a3262cc98bd2634c2d8b8b7122de88b7aa368ccdb0336e90e5ad39c08e71239e48eba44d91937494dd8557495656d5c44571916c1d5b1916d4c5b5716d648cbda3a818ea265a3396a265ac996b465af19b0766cd22d86a5a299b0d0e5953aeb159638cb38e71a571d23aa92d878da2b36eb1361e4dd656c35968ae6c35 ++
      wordBlock 18 50 0x2d524bb4936d2d36d64dea966d25a34a53a4976926da52d2a4b50135204e48d3ad3156d15640d59135765168425a409691a8c91a32668f68a527494a12624498a10e5a55652e32d62e8a4bb59350a4d4d135444d5a9398c8e6f24e06938624e56939624e6895c34576b166f28e8a63b59⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible19Modes.m1270.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨15,
      wordBlock 18 60 0x780d6b01eac47ad02bb52a6d511b73d2ddacb80d6e045b81d5362e4d8d936664d9d9374955d2558335656d5c44575916c2d5b1916d4c6c1d9b9926e6a9ba816ea25da4476991da7476a05da8976e51dba478235ea64ac19ab4c9af34abd12b5326dc44bb192ed12bb469361a4dd7aec72560ad59637a689ebacad346bcf26c119361e5b1d2ec74 ++
      wordBlock 18 51 0x1ea1cb9695bb194dc493d9276d2ddb937a44adda4b9476eccdbb692b511ad466bc72b9356e5954f689563155b455d9459b2968427610dd8837644de01d7a409eb4cac0babc62b41ced501b8076e48d5652de1957ae52b0ceac35abcca4e469395a598c9671a6e189b91a6ed65d02b742add1ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible19Modes.m1270.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨17,
      wordBlock 18 60 0xb841432f60d32435490e34839920e6a8536414e9054c9153c455491656c635c18e9065ad1a34869928c8ba32f68ea263cd29686e5a3396a065a8996b265af19b0766c2d9b2166cd2ac19abd12b444ed11bb53c6dc44b7192ecca96ab26cf5bb3d432ce0d344355914d3059631965469a28c87a32ce8f3ca3aa9ac11ad103b5346dc74968ae5aa9 ++
      wordBlock 18 49 0x2d08bac45ae065b9194386294e926ba49b5926d95bb18aeda519214648d8c99a3b6198a126a8caf18ad073b8076e11d0cb5838ca18e5065a58cb5a3ccaac33ab0d60e468395a152a45591156a462cc18bd23a198ed66623498a3262ccac07ab11eb40aed4a9b76b2e035b81d6e085⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible19Modes.m1270.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨21,
      wordBlock 18 60 0x6c079b8626e469bb59740ade035b52a6d511b76b2e035cc07b6035d89d3628cd9bc9b0766e649b9aa6ea25da7476a05da8976e51dba47a649ea447ae92b076ad326bcd2af40ad11bb5326d4f1b7192ec64bb32aecd2bb46b3681cdaa73702cdd275364d5a075689d82b7635cd8d93671276ab2ec72cdc65e9a2ad347534c6e689baa9b71d3671a ++
      wordBlock 18 40 0x7452dd94bb8696e5a5cc45b3316761cee51dccab9d9637aab2bc72b965732ced5c65d8437620dd9137a109eb5caf68abdaab9116e48dcc99b3286d40cf5284d5b4756f1d5c45e19578695eb94ac33ab0d6af32b514bd458f5761⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible19Modes.m1270.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span3214 : BetaIrreducible19Modes.m3214.Ranked models[3]! BetaPrefixes.p331 120 136 :=
  (((((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)))))

theorem span1270 : BetaIrreducible19Modes.m1270.Ranked models[3]! BetaPrefixes.p33 0 10 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input20 (by decide +kernel) h20)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input22 (by decide +kernel) h22)).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input25 (by decide +kernel) h25)))))


end Seven.GateBits.BetaIrreducible19Rows4
