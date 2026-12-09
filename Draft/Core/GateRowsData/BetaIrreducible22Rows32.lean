module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible22Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible22Rows32

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xb81d6e0f5b9016e44d0cb9834e90d50435490e608399214d90537414e9054c11552459531656c636418e9065851963465ad1a30869921a66a32268cbda3a898eb263cd29686e5a8996b266cad9b34ab06eac3dab4e9af34abd12af4aad11bb44ced4c9b7152dc64bb44a5d6cb86d4399a18dd23a999b256b05eb71b2ed220d5a453b41a36ab0de ++
      wordBlock 18 51 0x25b8b9682458930cd1852648f64a5c149b6566da59b6b6b489b8276e40db943459138c91a3c2a9a8726b5cad406bc62b41ced481b5406e01db92365a0b9688e5a9996a865ae19b0566ca5bb152ece20e46854a9189d2520494ed25c94972b25dac988d262749a9326adcac47ad02bb52a6ddac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible22Modes.m1234.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0xb80d6e0f5b9016e44dcc07b316ecc81b3326d40af6035d9bc9b0766e609b9926ea25da6476a25dba4782b5e9827a649ea5c7a991eb8c7ae72b0f6ad306b4c9ad3a6bcd2af3aabd12af4aad11bb44ced4c9b7152ec64bb34aed12cda27515bd4d9356b1d5d27609dd8d136364d9c2b30de6ea65da4cac17ad12bb71b2ed22cda45e1b5ac37b516b ++
      wordBlock 18 29 0x1bb6178075ea8c7ad32b02eaf18abda2b7652e485cc2bb3246d40cf5274d4a1356d1d5c4766ca76a66ec6cbb38b3732cdd45bb59740add1b37600de035ac07addac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible22Modes.m1234.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0xcc47b316eccc9b502bd42af6035d89d032e60cbd834c90d50435490e30838d20e648536414dd0538414e9054c11552459531656c636418e9065851963465ad1a30868d21a648699a8c89a32f68eb263ae18f3aa5a1b96a265ac99b34b3689cdc4b3749d44cf5374d5ac75751d5dc7609dd9c2a63b48ea665ad99b2573691d44ac68da8c81b516b ++
      wordBlock 18 33 0x25a09d99c852641a44a32769ae726da51644e32668f0aa6a1ccc0bb3266d40cf5711d8077624496a866c159b0966ca50e46854a9156a46274970b25c94972b25dac988d262749a933301e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible22Modes.m1234.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x35a44e6f24e469395a4f5a95dac59929667259bc968dacc07b311ecc57b316eccc9b502bd42af6274d9bc8b6362dc48b7923686cdba439034e585396b4e71239e48eb9c3ae91367655dc558135606d59435654d595b571916c2d5b1916d64cda27511bd456f5364d4dd35689d5ac75749d82776364d9c48bad959ec8db235b5b360b539ecb516b ++
      wordBlock 18 44 0x2d84936ce4f3ab32a6cdb5b626435b44e48d4f68956315765330aecc99b5033d4a1356d1d5c47611dd891366ca2d858b70a2de28da0b3688cdb0b36e31360e4d85937514ddc56c155b0956c54cdc2b37512d5a4ba192ec64bb212ed64d429352a4d5a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible22Modes.m1234.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x49dd9470a51cc94776871521c6c873b642b6933b4942d256b49b1b28474a6f12ae8d181b480752035499d9295b4b695407351d3a102e842ba1b5c87356223488bda423692d2e4cad286d4c1b3445b9416b8437a20dd9292c96162a884c60a31cc8ca0b32c2ccb8b45859165645d591c545182a1c148b2962ce526870c632470b126318a8664c2a ++
      wordBlock 18 21 0x98122604d22244889a440991034981a266489993312b5191b488d1236448d9a4276910a644c991334aa992aa84ab9b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible22Modes.m3016.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x51839470a51cc947768715244e8931a89990298d8c02b31220c4a831bc8cb4b440b9181b46441195b498d9281b4a56d2da5500ad4270888d2223688982227088bda2a1b8b196402b908da42709122244c891b2a46f292d2e4cad505ae10de875b09b9c314a0ca0b45859165645d59185886a721c1488ac22ca5933a895a825c58c5a888bc11d6c ++
      wordBlock 18 17 0x9813312b5223448d9123664ad6d2b638ad6c989048c824448266609a9c29cd8aa232a890c58d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible22Modes.m3016.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x8705644e8931a8901e250b4aba4310a4c42d316a5195a480752035489c129184b5914749530b6101e842ba1b5c880d6223688982227088bda4236909c244c891bca4c2d25a589adc2ab6527b18437a1d6c254a0961626e70aa212ae64c508314a0c73231e2916164595918584755127714a1621cec88b822a218aa662ae18b0962ca5498c5474a ++
      wordBlock 18 15 0x999a488992374252b4999231235236491335232091120aa992aa85460e51c294732⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible22Modes.m3016.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x266409b1b276509dac2b694c48831320c5ad31b28c6f232a2d195b466411d94476b12360499d929184ad652da5509c1474952d2e16d688982227088bda23608ad662b618b1962da59122246f292d2e4cad255a0a1b54a361416b8437a23b090ec0952826e70a731314a0cb0b459591858465412771531aa22b088b822ca5933a895a8316a242f0 ++
      wordBlock 18 24 0x2624d23269113519138899a448d26241232091120999826a70a9982aa64aaa148dc1273150dc1470a51cca14e8913a24c6a252a096d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible22Modes.m3016.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0x250b494a82ae90c429310b4c488312a0c5a945b59191046461195b46d711cd4476511dac48075203548d81291851b2946f251d254c2d536aa1cd2876b2201d888da22f488bda40ab90bda4488930b64cad255a09adc49ec5416b8437a1c95254a09b9c29cc4aa212ae64c50831e28cb0b45859195051dca2a998ab862c252ac65474a87350c7b2 ++
      wordBlock 18 20 0x26668a8984889a44099103644e926649191b910a644c991334989048c80aa992aa85237049cc546095183a1c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible22Modes.m3016.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x51c294732871521c6c256b4991028074a11d310b4c488316b5181b480d52360498d926764a06d29184ad854073840ba22368ad662da5900ae42369122244a892d2cad25306cd116e505ad464e875b24a4b254a0c70a31cc8ca0b32c2ccb8b45859165645d59195049dc5460a8705222a088ac22c2590ac09a1c465611c2c868721c2c930a8c7b2 ++
      wordBlock 18 14 0x91034981a2664899938899a2276909d8989048c80aa232aa64aaa12ae6d2370⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible22Modes.m3016.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0x6614d999a66e6dab9ba427a9656a817aa09da82d6c70a4606d1a1c49bc5281b4a56d2a19519d999926664d9a1c6a865aa636a991cb4ba70b29cd5a744aada5b1326c4cd4b495464e51ec94a4b458591756470511c54471b12c2551829905e641b99a5c682d5aaa1a417a906ea71529c6cb01aec12bb04cecd2a498c54c2a701cdc1aba83d5ca4b ++
      wordBlock 18 8 0x6654d95ad6ad91c5adb09dac48da5a594776⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible22Modes.m3016.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 59 0x12a1b6614ec70a468712636499d9295b4b69546f251d394b4b656a1c48872d2e9716ab696c5a84a361416b5292dc1b570ec1c448a7252a1b5a8c82c64a458591656471b14c6a641b99858666619a5c66a719b9c68275a0b56a161a998a417a90eea44ba9468a54a2c06bb1422c528b34a91c2c4b1959990a447aa075686d5ca4ba437ac448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible22Modes.m3016.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0x51bd92ad9711351c154b395460ea8276a0b5b02cd236049bc5463652d2d4c2d656a1a3a06ad86ada5b09c2c4c9b1336c5a8705adc448a86d6a320b11351616461411858465411c54471b127714a1612c25661419858666619a5c66e71a0b568675a8986a661aa996aa85c0b3a43ba9468a54a2a05db04aec133b1421263166641a1b5a437ac448 ++
      wordBlock 18 2 0x473b546ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible22Modes.m3016.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0xab296c70a46569201d480d526764a46146f251d254c2d664419d94676b1a035681d9a2706ad65ab616ae91c270736aa9716a744aa076a847ac672b1bc9c448a8c82c64a4585916564755128584b095909e66141985866e71aa996aa86905ea41ba912ea54a29cecb13a2c508b14a2cc6a498c5474a642b9aba1a44791d6c5192a90dea8376c448 ++
      wordBlock 18 12 0x66549ac256ad911adc4ab65a3b4a8c992a214b395946866669c468⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible22Modes.m3016.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0x49bd92a1b655a11c155282d946866542c70a45b591c2d48d8126764a46199936a561ab196ad85aba372d2e9716a89c2c2f0b1bcacc2a4b4959893705adc448a837ac1b3b192916564a161905e641b9985066161a19d6a261c0b372e2e905ea41ba90eea51a29528a84d6c12bb04cec468b13a2c508518c94672530a9464a66241a1b5ab496c448 ++
      wordBlock 18 2 0x4a88d1a1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible22Modes.m3016.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0x468712360498d926f14a06d29184ad852c64500ad403351bc9995866649ab616ae91c033736aa901ea446e9910a734aa6f1b1222c4c9b1bcacdaa49ec5464e51ec94a4b645b998936ac86a320458591656465411c14471b11d5451dc9905e662619b9c6a261aa99701ae906ea54a29c6ca73b2c06bb04aec133470b1aba1702aec07366241ca4b ++
      wordBlock 18 11 0x2909b4a98d2ad9655a1c5686614da2b0a595aa05eb02cec4e9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible22Modes.m3016.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0x5282e952da8276a0b5b1c2926f151b2946f2656a199936a991ab61709c1c488712a2c02bb1222c4a8b1326c5a849ec52d25711229c94a86d6c1b3b11351850461611c54471b128584b0959850661619898666619a5c66a71a0b568675a8586ae65cb8ba51a2a05da84d6c133b11a2ccea4b195463251d294c2aa73511d6c686d5c1b3ab496c448 ++
      wordBlock 18 4 0x46b712ad9711351c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible22Modes.m3016.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0x533aac70a45b592360499d92b59509c146f252d2d95a868e81ab61716a29716ab69598936ac85c16b706d5c448a837aa1b5a8c811c54471b127714a1614c6a64179906e661419858666619a5c66e71a09d682d5a998702ce905ea41ba90eea44ba9468a54a2a05db04cec468b1422c528465612c6566641c0ab72a2e911e519299890686d690de ++
      wordBlock 18 3 0x126f6711351a5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible22Modes.m3016.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0x48075203548d8126f14a4612a194b591463651b2946f252d2d4c2d64079902e652a19910664619958666499b5c676b1a0356a461ab596ad85aba472d2dcdaaa407a902ea446e96d6a64429cd2a7652a035b1222c4c949ec5416b51ec998936ac86a3204585919504b095477266e71a0b56ae669528b04aec133b142126314a561aba172a2ea0dd ++
      wordBlock 18 19 0x2c48d46b712ad9655a29696470551cec4a8852ce56666aa09da82d6a731ab096aca5b13a516d6470b51d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible22Modes.m3016.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0x651a1999a711a2c50d4606d1910470b51cd4499d926f14a4612b5966441999368075a0356ad65ab616b695c033a5c5a9d12a89c2c0334b495c448a837ac1b3b192916564755127714a1612c2551829905e641b99850661619b9c6ae65cb8ba417a906ea51a29528a73b2a135b04aec468b13a2c508b31aacd2a518c94672530aa911e706cec448 ++
      wordBlock 18 7 0x12a234a86d46c96ad911adc470554a0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible22Modes.m3016.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 60 0xa426d2a1b656b5c5ad715a14a0b6614d999a66e6ea05eb1c291a1c48d812636499d9281b519d999586664999936ae8e901ea70b29d15ab192ada5b00cec488b30a92d255292ea1b5a8c811616459591756470511c54471b12c2551829905e66971a898701adcb8ba417a906ea54a2a135b01aec12bb14211958530a9c1abb01cd9890686d5ca4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible22Modes.m3016.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0x498d92b5951bc995a86ae91c4a872d2e901ea76529daca9bc6ada5b00aec033b09c2c488b12a2c4c9b16a2c6cab1bc927b1505ad4a4b70ec1c448a7252a1b5b11351616459591756461411858471b11d54661419858662619998669719a9c682d5a19d6a161a8986ae65c06ba417a9468a8176c06b470b12c6551d2999906ae859890686d6c448 ++
      wordBlock 18 8 0x4ab654c6d6614e9656a8276a0b5468711b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible22Modes.m3016.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 60 0x4b395470a531b6952da8276a0b5b1c292da5646ad95a86664da260709c1c5a8a76b2c488b12a2c4c9b1336c5a84b4959c94711229c94a86d6c1b3b11351616461411c54471b128584b095460a642799850661619898666619a5c66e71a05d68275a19d6a161a998a51a2a05da84d6ace5b04aec133b11a12631518c94c2a681d59890706cec448 ++
      wordBlock 18 6 0x4686d46ce51bd9c5ad4ab65c44d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible22Modes.m3016.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0x49bc5295b4a86546f251d394b4b64079915e668719b5c68075c02b700cdcb4ba5c5a9d12a8bc2c2f0b1336c6f2505ad4a4b645baa320b19291616459591c14471b11d544a1612c25531a9906e66141985866971a09d682d5aa996aa86905ea44ba9468a53a29528a71b2ace5b1422c528b34a91c2c642b9c073a447aa0f5b01cdca4ba8376c448 ++
      wordBlock 18 11 0x199536ad6dab636ad9194686614dc468b1c29181b468712270⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible22Modes.m3016.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0xb1226c4a9845ba416b0666c4376113a444ed1163622b6a427ac4e9056b416d6066481b5c08d90236609bc4295b10bd845ad12d2e102e842ba16d686d721cad883d626f18b6964033908da4b4b936aa9cd5a744a9d15ab696c033b03dac4cd0ab6447b28437a1d6c883761c148aa662aa1a417a906ea71529c6ca84d6ace5b01aec12ba437aa0dd ++
      wordBlock 18 15 0x1c54114b44b0b06448191306468191b07648291b0ae8e40f591226448d912a6c276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible22Modes.m3016.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 59 0x22366845ba416b06e70450811636209d0a4604270116b446ca11bc84b4b86d7222f692d2e4cada5c5a9cd2a83daada5b00cc18901112210de875b243b09292e9c94a86d6a8d8b113414e806660299886a721c1488ac222e08b29642b0a43ba912ea51a294e8a7152a05db01aec468056a018d00664023a0116a2a075ab19428d810ec290de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible22Modes.m3016.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 60 0xac642b2106e704508a614019100646044c91133445ad12d2e20f588bda26f1902ae427090bda4b4b930b64cada407a902eb03d8189008c802ad98437a20dd88ec243b0a7252c44d066602370116221a9c88a8222b08a8862a998aa862ae18b0962ca58b39690eea51a29c54a8176c12b056a01958a81d6a0f5ab194156810ec22ad9a437aa0dd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible22Modes.m3016.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0xab294191006460199208e902ba11133445a911d2a10ae88076203588bda26f18ad864cad936aa9716a64429cd2a7652a035a81daa918b03dac270b19c8232008ed027b10ab644448115a447b2135aa10de85a5a1c95a8c8014e88a8862a998b0962ca58b396905ea41ba9468ab396c468b31a818d088bc242f0a73521adc8ab6690dea8376c448 ++
      wordBlock 18 8 0x8ad9240ad051a0152806e704508114a2ac25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible22Modes.m3016.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0x86a6e237089ac415ad0644019180664819930a4602b590b69446ca11bc84b4b852a216d6880d6227088bda2b598b696402b900ce46f292d2e4daaa5b5a98d0a80d6a076ab696c02bb00cc44488437aa8d8b192814e810dc222a088ac22aa18b09642b09282e4ceaa41ba9468a53a29528a84d6c4e8b33aacd2a0656022f008d8028d8a437ac448 ++
      wordBlock 18 9 0x2c40d089d82b19a89d82b21905ac4508114a04b8b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible22Modes.m3016.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0x114a240b390dc2a05eab39019100646019920765023660ae8444c9116a44daa840ba1b5c876b2223688bd240339122244a891bca4daaa407a9910a734ac02bb00cec488b1326cdaa0624018da06b70232008ed027b1135aa4a4b08dc21c1488a822a998aa8642b0a417a906ea71529c6ca73b2c06bb04ac1958870b21cd492a2e9cd486b722ad9 ++
      wordBlock 18 9 0x2b190ae929913a807aa276b09d82b21905ac2ae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible22Modes.m3016.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1234 : BetaIrreducible22Modes.m1234.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span3016 : BetaIrreducible22Modes.m3016.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible22Rows32
