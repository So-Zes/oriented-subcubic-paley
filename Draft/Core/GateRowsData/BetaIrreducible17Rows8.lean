module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible17Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible17Rows8

def input0 : Chunk := ⟨24,
      wordBlock 18 60 0x38079302b4e10d3b63540d5588358079624659d3b3903ced8f5791d8a1b6306d9d38b42d2d6b4bb612ee90d50035bc4d7123a86ceb1b3ad7138404e4093d644f6a9563655bc5584059b29681bcc0bb30add40cf5274d5bc7601dd856f6280d8c0366cad9d24ba634e20d668ecc6acb4402e990d67639100e6ce4e201588059a256880cc6b733a4 ++
      wordBlock 18 51 0x152f43735735a8548d0bcad4ce935440d59cb64402f188dd154ca1b35a92f0b4bdad358c8ea8c4cd915791cd2a35073d5203550039a3b5075d43d4bdaa35c44ea1c58911681ad52075711d8477674a35bc8ea893ab2556f6566495d1259b275676d5bcb56f6d890366c92ee8cd03535414dd95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible17Modes.m3808.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x908d248d292a324c2c932b0901e240b895ad25c48a035298d8a9182a86cab1b2ae90ada5300acc033316b4c636336a9101e4656d1b5c470b5201d4a56d2b594ad852c64500ad4033509c1467651d254b4b530b614a885b5a1a1b870b61cad8734a201d88bda26f190bda46f292a24c234450a6281a28e90ada2336b1454952d3216d18634a281b ++
      wordBlock 18 56 0x32441126046d92248889b264632336511b6189b2897162a864c792475912c65518c94672870b21cac8aa264a8b240ac991328078c035440ad201e481d92266500d6102b8807a20f6900d640ad903da448d24e909429256a49711268649b1928e80a63230c011440495252632499c9295a4b1894440515221880863422880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible17Modes.m4780.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x51521a689719c9c79272a329a64aab26ac62440b9195b46d71201d489c1281b4a56d2c64500cd4270518d9474952d2d90ad652a1a07668981aa646b695c0ad709c1c488712a1ca89736aa96d6a734aa11ba8982a6f1aa462ac64b09c2c4c9450a59791699ca9b19b2b31142d515254b4c65e49a676709d1c676a5b469b1baa46aaa64aac6ec274 ++
      wordBlock 18 60 0x646ad9260649999993692229260a499a9cd5b1336c91346d85ac6271a39cd94a5c46a6caaa98ec2444719129584b1954672642b99a646ae85c0ab706adc99272a2e9c64a7352a075a83d6ac65b1402ccd2b3449102b48079215b488d92266500d595ad676b5a266689d1c48da644ea266a89d2a2f6b1bd91440495252632499c9281a4a5692d62 ++
      wordBlock 18 3 0x29a637210d1364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible17Modes.m4780.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x862021a198a20242349234a4caca6992aac905b5818d20656c1dac08bd8236409bc4295b0b69442f61132445ad11b2a101e852a216d68686e1c2d880d6223689bc62a1b900ae42f691bca4a89932b696d6a64429cd2a81daa260a9bc6a918b03dac4c9b1bca281aa6c66cacc0456c11ad05b4420f685b4618d289bca96d1aa46aaa64aac6ec274 ++
      wordBlock 18 54 0x136562488892369260b1336c712b2442c913046ac1b610857826ca103d44d9489b2a9711a9b2aaa63b09101364056a018d008d8023a00932425490a56042f01132045481264a1c2c872b21cd48aa262ac990bc24a8ba9326ac65b01cec4c8840ae201e900d6448d918daa266b19d8115e083d4295a106ac42f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible17Modes.m4780.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0xaac66ac62b2c6f1711c72b31d64cb2b74d12646b594a8666499d9468981aa646b695c076709c1c488712a1ca89736aa911ba5b5a9910a734aa11ba8982a270a9bc6a918b09c2c4c9b1b2b10adc52a31910c64631b5cc856f2364ca4632b61d12234689d2d2d9791b2b332d62652a5ada2709d1cdaca5b46a6f2aa46ac274c52a71b59ca46b4b4c ++
      wordBlock 18 60 0xa491a9260a499a9270b03d6c910b244f215ec9223248dd240f4910d244f49186b189c68e736529711a9b2aaa63c6d871d15d2a319ba46ae85c1ab7264a9cd4a83d6a4c9a9402ccd2c457b1280c4d932749d0c03474a656b5a266689d1c48d712b69913a646aa266a89dac2f6c644f191bca56f448dd12a5967669a25c67271e49ca8ca6992aac9 ++
      wordBlock 18 13 0x19843b141722867210ea505c4a1991ab64981926669215a48869235a4a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible17Modes.m4780.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0x457815a90a56841ab10bd218d0908d242f49234a4a8c92b324c2c932b31711d344815ad05b58195b066481b5c08bd826f10ad642b610b69442f6116b446ca11bc84b4b136aa101e852a216d68686e1c2d880d626f18a86e402b90bda46f2930b710adc446f14a8c5c4b1910c6d732364cad674b4b8a06b2d62103da14a985b4618d2c52a74b4c ++
      wordBlock 18 60 0x6e9027498921624888923710abc8d9b2488c92372549d1d3b4910046ac215e09b2840f51365226caca40b295ad2a30136404e90199008e8024c90a56042f0113204548870b21cac873522ac9c447b1364c84772360d02af47120ad702ba40b5902da411d244b4989bda4035903da448d912b644c991bc71913c646b295bcad8f448dd12a74549 ++
      wordBlock 18 8 0x89323274ed3454474e89b3b1b630664c1b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible17Modes.m4780.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0xd2d249429256a4971126864a3a049525295a4b1894548c5c471cacc75932cadd3448901e240b895ad264409d9428074a0352a460ab1b2b694c02b336a9101e46d711c2d480752035489c12b594b191402b500cd427051d254b4b530b710adc52a31910c8d932918cad674b4b308d11429d32b0a91a2b688c23646d65454952d331b59c744b2d64 ++
      wordBlock 18 60 0x45114a11e501d5244532440c913326491266465691b64c847b2488c92372549d2440a902336511b61c6d874a8c256a0971626e90aa1931e492c65518c94672c447b1280c4d931716c8d832689d1d28902b2644899132646c9992276a8a01e300d5102b480792076488d92266500b94035501d94236509db1913c646b191bca56f2b5bd123744a9 ++
      wordBlock 18 1 0xc990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible17Modes.m4780.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 60 0x98a1a681a9a348b5002e408bda235400d63635c48d79237650e5003a408e91a4e1013b614f1915244549d158405891167495a1016b4c8c0ba32808d20634a9940ce52809520656d19734a601d98a0266ca9aa266ac938c1954458e20cb02b2cc00b3a42e40cd03534c00e01e38c01302b4d1013b63540d554405891964408e2025485962026880 ++
      wordBlock 18 46 0x3b6b15b598dbc8d01d34c18e02e4c0cd344554075602e8c0ce688335404d71135e44db1b396b536764e1093c624f589595b8cbda62849aa326acc9b2b4bda53a40d52465ad2e348595b58b2362ee8cd23435414e3a44d0a5354955525642d59d3a38d29606e5cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible17Modes.m4780.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0x79e4abac9b5116d505b6b26db1bb7356dd15b847aea64bab31302e4c99938404ed853d64549115274558d958405807562445a06d68405ad31b2666ee91bda2749d1d48176649dd9478911e4857aa26b246ad102b902b4912d500b644ee244b9102e4c9ba409544579a3aba634c0ad344055101601e58919644059525dd9578919e689ae40ee6ce ++
      wordBlock 18 47 0x16c624c0d55b59adbc6b6f2af195344554075602e4d8d936764e1093c624f589595b6e109d84376e92bc62b735152465ad2db2806d2a1bda574919d27074a01e28079222b300b491ad300b8c02e9034d0a5384355525642d59d39b0ab6e10db8836e98dbba375a25d791⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible17Modes.m4780.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨17,
      wordBlock 18 60 0x186b638d29606e5cd598a1a681aaeb26d0f5b5116da64b6c6edcd5b7456e11eba992eacc0cd903daa15b4458d21765064c919b286b4c8c0ba32808d20634a98f2b6503394a02548195b465cd298a0266ca9a86eb246ad102b500ae40ad244b5402e244b9102e500b9b2ae902143d63883ae98c31ad1765466ce8c0ae3880952165880ae40ee6ce ++
      wordBlock 18 58 0xc3d664c80cd8033a00dbc8374916d645b5c1b6a86dac8dbc636f2ad416b6f1af1943ba3173545da519d3a30339407658d0980ba66d69a20ee6d6bac6434c90d6a632868f0aa52f49735262849aa326acc9b0b6b501af18ae505bb4483da50f6b057921ad2c6b598d216563695b5a6488acc02b900b491ad676b5bcae9030c3d8515b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible17Modes.m4780.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span3808 : BetaIrreducible17Modes.m3808.Ranked models[3]! BetaPrefixes.p33 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0)

theorem span4780 : BetaIrreducible17Modes.m4780.Ranked models[3]! BetaPrefixes.p33 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))


end Seven.GateBits.BetaIrreducible17Rows8
