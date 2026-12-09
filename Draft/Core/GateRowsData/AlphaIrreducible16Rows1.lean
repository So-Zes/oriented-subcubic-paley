module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible16Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible16Rows1

def input0 : Chunk := ⟨14,
      wordBlock 15 60 0xc60b8d8f1b3674c6ce8de56d675b1ad953b58d93a3286690ad2a5cd5bda2a4e953d6b68d903b2358d7b254e505d207a46b5a6328e6b2ada19b54b7a278e94b3ab8d5863b4e96b46d81e515d2c7aaa7682ed1ada98c6ae87ae15e610ae689d54bbaba08d5346e3a5cf5c2078d3338d675e ++
      wordBlock 15 21 0x3881a8898c09ad2d2d6d296d6adc54d2f5a8e98c6b4af3666b627b235c4339957745533aa81dcd1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible16Modes.m1597.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨15,
      wordBlock 15 60 0x7110f189ecabdaca4c149d2a3ad6ceb221646b0a762acc6bd9217488691ad698ca2194635906b2ad919e393c74a5914b3ab8d571eb0c1618ed21da74ca21a58f5566d1a60eae10dd31d11ea991718b183674e6086c215b3938627340eeb2d31dc74b8eb73cb042e106c6998d3b38d6cac ++
      wordBlock 15 19 0xde51dca5474aa3d8c6b48c37acb5e4e656a21d506c6cd9c41b3a5a60b5916c6993a33a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible16Modes.m1597.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨17,
      wordBlock 15 60 0xce98ceb1a305a60b4c5b2a76883260650cd215ad4b8727722f6b293052f4a60d6442c8d608ec90b92a7488695ad699ad6594735916d0cdea5e3952c8a59d5c6ac305af4d2c5b5336ad50f5a23d5322e315cd5cd1cc215b39379170c0eea5dd654d5aa2173cae7a6085c20d8d3338f675a ++
      wordBlock 15 19 0xe206c7ab08d64cce6a5cd53a8178c163570a66959d91bb5658d63885a999541b054e362⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible16Modes.m1597.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨21,
      wordBlock 15 60 0x7156f189ecad274a8c151d6a8cd711b207646b156631ec90b92a7488691ad519ad8d944328c6b20d655b23366278e4f1d296452ceae336182c315a74b6076c472886511d2c1a58f554eaabd90aea32a645c62c23d8c1b1b06711610ad9c9d54baaba08b440ee3a5c75c2079c6b38f6cac ++
      wordBlock 15 12 0x70eb51d2a8f62abc635a565b465a62b63db445a54b872⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible16Modes.m1597.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨22,
      wordBlock 15 60 0x6910d6a5c443b917b44f6b286ad2f4aa335bcac81d910b999823b0b1e310c90b92a72a46910d2b5ad335acb288651cda19bd137a9a5994b3ab8cdaf4b6076c474b06963d557b569855b883a1eb73571436360610ada39cd13aab7752eeb2a6ad510b9e573d30436348c6999d673ad6d62 ++
      wordBlock 15 19 0x163d5c42b99177454466a6654cec6078d8b1b1e74c6758f216c796d10da23b5819433485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible16Modes.m1597.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨24,
      wordBlock 15 60 0xb635b2a7655ed63648cc9d1a4434a974e8f68a831d115a48d49d2c81d91aba0b746b1af64a9ca91a40f488691ad6b2d655b54b7a278e9618ed3a5b11ca2394574b06aabda0bb5318d5bba3aa0b857b1b06711ce9cc20dcd13aa97757411a881d510aa236c66e3a6103c6998d3b38d6759 ++
      wordBlock 15 19 0x1b585ad5bdaba60b51d2b885d1dc635a565b336d59708ce655dd15446c6c74c41b3a3688⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible16Modes.m1597.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 15 60 0x841846acbd119033b2a768901aa15e54c6ad316a6402b81eb1216368ca3495a248309072411482b208a4119103220a487891619a3386a810d023234c469c906521aaa2b810b021a268c4d58c35187a415c83228525414dd1a74e5034a10d616428699aa48d0a8a971a37569d79431ac74 ++
      wordBlock 15 15 0x74c953646992e64b1b254c99ab3a34818d1af2a74811d035627ac6a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible16Modes.m1603.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨1,
      wordBlock 15 60 0x42bc89815a62b638057087a24444c88d9d1bca646120e261c4e31228245590472282471110626204c789c813ac334070d1022a046469c918123aaa2b54590216268488891e499c9421ac2c58c508d25464cac260c4e80ac815952c3c5c68b8f1a2c3758911530f2c3485912342515ccf2 ++
      wordBlock 15 3 0x4078cc82075⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible16Modes.m1603.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨3,
      wordBlock 15 60 0x44c0ad6600f40f589911b46642cccc241c4c3920aa4504aa32388883131027586688e1aa0464698906521aa4604ab2a8a6042c08689a3186630f48f2285256a4bc89a194ce4a5696b1428685e928665664cd5260c5440b0c961e2e3c68a4dd49bac4eb29d694302962586ab1ca514ccf4 ++
      wordBlock 15 1 0x2035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible16Modes.m1603.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨7,
      wordBlock 15 60 0x223c6468cc81d953b5881d5123226044e899895acab63588b02ae1684485891112a636746f299184c389c4255191c12388881910626204eb1022a04648c091d52aca5608107021644448ab91e45c44d8ca67258c52a32656130627405440b8d171e488a95214302c748511220e4684aac ++
      wordBlock 15 6 0x13a8caa399c46cad32f4cb5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible16Modes.m1603.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨8,
      wordBlock 15 60 0x403c80d51b026294ec4ad315acad4c5ab502ae07ac4858da31bca666120e26104e3120a9103243c4c409d619a2386a8d212aca5605453021604344d189ab186644448ab91e450a4ad497112f2268654ad2d62850d0bd25664cd52b225878b8c9a2937526eb1214a54852c6b0d6514ccf5 ++
      wordBlock 15 3 0x56853189910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible16Modes.m1603.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨10,
      wordBlock 15 60 0x803d00ae01ac0ab843d08b224444a98c652a0e60d120e261090552a8c8239141228c8819105243c48b098819a23868810d023234c469c90d52aca5605457020e30d461e90572220a8296322e226c64dd1a74e508708d261615112a2a5654b0d171937569521431a9605868b1d2441caa9 ++
      wordBlock 15 8 0x58d92a2d0af227446c0ad315acad4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible16Modes.m1603.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨14,
      wordBlock 15 60 0x6952e6ae831d0cea4e953d6b68d903b23584570b1e4a9d235ad31b2f379ab5d36caf65aed74651cd655b4336a96f44f1d2967571ab0c7690ed3a5ad1ca2ba58f554ec85da0bb46b6a631ab7086e98ddd1d0f5aa0b7356e8ae15ec50d9a3b3a7304370c6e68a881d4d1a9ab8217147634c ++
      wordBlock 15 11 0xe1cea8ee2ae75335336e366366ce64c2399233274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible16Modes.m1603.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨15,
      wordBlock 15 60 0xb23571171566310c6bd9217488691ad699ad8db2d365eb4d7b2d76ba32886518d641acab646a5914b3ab8d571eb0c7690ed3a6510d2c7aab3642ed1ada98c1d5c21b99074c6ea3283ad11ea88b5322e31615ec60d9d39823308570c4e681d563baca08d441ad31e288c6999c6b38f6cac ++
      wordBlock 15 10 0x2e7158f2690ae1c9e563d95a8eb5b3ab7958d0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible16Modes.m1603.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨17,
      wordBlock 15 60 0xa8c153d6c68591ac11d8c4318f6485cd539d8b488691ad2b5ad335acb79ab5d9b4cb6ba328e6b22d919b4337a26f52f1ca967571aae3d618ad68daf4ca21a58b554ec85da35b5336ad50f5a23d5322e31611ec50d8c1982330866d1cde45c3039a27552eeb282354d5b599841b1a66d62 ++
      wordBlock 15 14 0x1dd0d508c16b63cb2acd0c564c0d215a54b5a970e4ee4686ad2f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible16Modes.m1603.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨21,
      wordBlock 15 60 0xc5598c7b242e548d221aa3358ceb636cbd6caf65ab2886518d655b2336a978e94b22967571ab0c1618ad3a5b03b623a5834b1eaacd90bb23368d30757106e641d465075a23d5116a645c62c157847b1836360ce22c119841b6727340eaadd5654d0b63371d2e796083c6919c7b3acecac ++
      wordBlock 15 4 0x7b2b51d6b88d903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible16Modes.m1603.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨22,
      wordBlock 15 60 0xa5e953d6a8cd6ceae23640ec885cccc11d858f1886485c91192a72a46903d221a56b5a6369e6f356caf65ab288651cd645b4336a96f454b32b8cdad1b5e96c0ed88e963d553aaaf642ed4cdab4c2adc41d0f5b9ab8a1b1b06711610ae689d55bba9a9a35356d8cdcf4c2078d231a66d62 ++
      wordBlock 15 15 0x18abb380bba1c256f2174a438a36910d2a5ad4b8887506f6b286750d5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible16Modes.m1603.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨24,
      wordBlock 15 60 0xa48d49d2a8cd711b2217416e8d6310c6bd92a7441e910d235ad335acb65e6d32de6ad365b29da65b5d194435956d52de8ab8cd71ab0c7690ed3a6960d553b4176a630ab6356e10dc41ba6377475417055e360ce239d39821b8637344eaae881d511aa2b698ed8cdc74c5118d331a76d15 ++
      wordBlock 15 14 0x3045e551b8d98a831a33063648cd2a5c4439ab74e8f655ed15063⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible16Modes.m1603.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨0,
      wordBlock 15 60 0x819d0346354911a235850d4c819b033b4480ad03a2159448c89d13232835543d007a054c0f2843d08ae242c4a9899d18d6642920e271890552a8c82391c4440c90f122b334481191a6241e810b134630f482b2c6a5e54d0f26355856b58c981959534566eb1223275952c70b3a442ccf2 ++
      wordBlock 15 25 0x1d0a54a91a84bc29b134ccca9996a1c68d958d2b5a64693133a6491995364699911aa50e16311a23a3485315232a74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible16Modes.m1605.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨1,
      wordBlock 15 60 0x548d033a46348d6205646b0bd119103606744100f207444c08d8d3302b4c803d00ae242c4888d9d1bca642cc88241c4c209c6241548a122824711103243c4e549d619a2386a81191a6243548c091d1515c888919d23c8ad61710343d0a16567130327445654b0f171a3758953163a4a2b ++
      wordBlock 15 14 0x14072b5c5ab8850d107255c2e1068393382c6c944732a10a62163⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible16Modes.m1605.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨3,
      wordBlock 15 60 0x485d235880f1035283c5e88bd6191032347688ed6201e406a85651302b4c56b2b5316acc0a9843d12a626746358de52b46579120e2610905645048e2243c4c4098d19a2408c9566042c4d18c3d222246748f22c6a5e54d8d1ba24ce89d3266895952c3c5c68dd6244650c0b1d21674aa9 ++
      wordBlock 15 21 0x22702754958620ac82e2e6499414282c6c5aa2b58667111953a35033a068c4358d0a4c08999240e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible16Modes.m1605.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨7,
      wordBlock 15 60 0x362076b112322604c8c99815302b595a99122234446f295a33216644120e26104e3120aa4504aa3208e471121e26204c689ca93ac334470d51a6243548c091d12aca56389a320ae44448a9919d23c8a1595032e20a0794232c60846b0a16544123527445c69215a54c58e9207a468caa9 ++
      wordBlock 15 17 0x1823441d1054ac6260e52a30b8a54ccaa0982a4cc923648992f44640cc881b03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible16Modes.m1605.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨8,
      wordBlock 15 60 0x203c5eb0c81991036066c40ed6201e406a8565415aa605698ad655b1ad4c5ab300d6054c42b8911133a31ac6ce8de52bc920aa45090472281023241e486a91812aca563810b20ae44448a92a0658d4bca9b1a4c6a99d13a6295995113344a8815952c3c5c68d159bac488ca58d63a48d1 ++
      wordBlock 15 19 0xa52d6224615882a5cc8d84260e5286b1b16a8ca9995412b8a6711195819d0346342a543⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible16Modes.m1605.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨10,
      wordBlock 15 60 0x4a87205480f111a2358640cc88191a332a6c40eca9da2405680d503a224644e8a8795302b4c56b300ae079448889532b46642920e48a09546411c8a091c4440c90f122b334470d5023234c4ab2958e042c82b906b22214acac2b5ac7287a54413032a206eb14302c35859d2216468caa9 ++
      wordBlock 15 18 0xcc2cc1d48665420d071b185286b0561634aa0232a4688e819d1a443ca91a0671223⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible16Modes.m1605.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨14,
      wordBlock 15 60 0xac8dac0db46b6b5b4bd699b689ed2b648cc9d1a42b4a974e8f68a868d246a4e94c0eb6756d1b207646ae81dd1ac2999217254e685cd53a40f48d365e6d33b2d76993646b48d6c0f4b1ec85da06c1d18d63885a1e5511b08d6159c6078d8d82337957344eeb28235103a9a36b3b1a66d63 ++
      wordBlock 15 28 0x693349b3499348d716aee52933545ea8cd732b195e9136cccde96d6b5b13d91bb52d8cd3a5e771943a6e715d2bc2e99ad59d63c85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible16Modes.m1605.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨15,
      wordBlock 15 60 0x790b6339b385a5eb4cdb2836543285690ad221ad6388878c0f6569235260a5e551d2b6756f2ae216442c8d614cc62192172446910d235ad335b1b65eb657b2d594435956c8cd981bd152ceb48d69d2d81e510d90bb2236a63074708d8d8d82338607344eeb2881daceb8e98d3338d6d10 ++
      wordBlock 15 29 0x349dc96ad2a1c545066a1ad5462b6b58d6b8898aa338136a8796b638ad6b6d18dab8e179dc6506ca88971b3095e15cc56b8ccb3993395⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible16Modes.m1605.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨17,
      wordBlock 15 60 0x632ac9199303446690ad2a5c443a747b44f6b286750d1a48d49829795910b235746b188631ac90b92a7342e910d235ad65b2f36996f3569b36996d746510d655b2336a96f594b3ab8d5860b4e96b46d796d4cdab2c2a5c235cd1c2b39c4182336886f2ae181cd13baca9a36c6ae796085 ++
      wordBlock 15 32 0xa650c97b6aa308d691ae6a9dca545eb205732b1546902a6116c0b681309970bcea6682f50f1b9c58c0b19966b5cea39dd2b306559b5956b8b6a8ed61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible16Modes.m1605.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨21,
      wordBlock 15 60 0xb631b2a192332856744d215a4434a96b58e2a5e303d95a48d498293a52f2a8c15b3ab885846b1a3640f1886485ca079533481e910d235a5675446b636cbd6caf65ab5956c8cd981bd13c74a59d5c6ad68db03b621a58f554ec85d911b531d445c60cd119c41cd13aa9a9a371d31a6671a ++
      wordBlock 15 29 0x36b0b4b1b4a1ac63a81a5c5711338169516f556bc76ae385e753354aee3662b5c6e99cc99cab3ac79115982c6758f2cab3958f5883670⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible16Modes.m1605.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨22,
      wordBlock 15 60 0xdac2c655a4438887152f68a86750d1b2076442e8d6485c91192a7281e903d221a5675446b59d6c6d979b4cb79ab4d96ba6d95ed32dae8d655b2336856d52de89bd63c74b5a36bcad81db10ca21a58f6a66d596152e981d445446a99d73473a630856ce8de55c303baca9a373cb042e71a ++
      wordBlock 15 32 0xce1592d7495b78ad942e1c2a2f54f1aa317112e656761d103a4634a8ec81da04e205dc6505eaa5771b2e7160b5cd6b9ccb3a8e774cab3958f44436b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible16Modes.m1605.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨24,
      wordBlock 15 60 0x6910d2a5c443a4674e8f6568675246a4e94c0ec68d903b221646ae8d6488c953a217481e910d235a5675445a6cb5d36caf65aed32a59d6182d235a74b5a36c0ed886510d2c7aaa7642ed036358e655d303a88a0e943caa81e11ac6078d8d823308570c0e68a881da60b59d73cb1a66d63 ++
      wordBlock 15 46 0x19ce6333c6e6c97a9365870d256c999c5ad266a8e1732b189e32bc6b992072a5e951796b638b595ed4b60bcc2d58cd3a5e7532ee3282f552bb9c574af0ba33ac790b63cb2ace8a9d621697ad846d13632ac6899233274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible16Modes.m1605.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

theorem span1597 : AlphaIrreducible16Modes.m1597.Ranked models[1]! AlphaPrefixes.p31 6 12 :=
  (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5))))

theorem span1603 : AlphaIrreducible16Modes.m1603.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input17 (by decide +kernel) h17)))))

theorem span1605 : AlphaIrreducible16Modes.m1605.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input23 (by decide +kernel) h23)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input29 (by decide +kernel) h29)))))


end Seven.GateBits.AlphaIrreducible16Rows1
