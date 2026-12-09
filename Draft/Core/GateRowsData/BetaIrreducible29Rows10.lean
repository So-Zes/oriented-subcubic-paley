module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows10

def input0 : Chunk := ⟨22,
      wordBlock 18 60 0x94c025cd698c026b1bcc2a331adcce935791d8463674b0c99834a90e40852741520458d11644c624419234654c1a46a3b618f2a63daa948ce5cd198a166aca9ad73302ecc2a73302d40cf601dd846b6244d8a17668dd9b28681c9ac7733a1d5e4c342e148cc681d1a11233028f19a5d139ac6b31aad5e5033610d6a859941932a6a1d9aa375281 ++
      wordBlock 18 13 0x356738f2b75280d847762800d11b5074d59d034290d0b452361a06a3300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m1546.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨24,
      wordBlock 18 60 0x5620d6880cc2a331adccc076118d9d2cb4a92ed84d4813540cd6f135e50e6ca3ac68eb5c4f5853daa55bc559135765166ca5a075691acc0bb30a9cc99b3302d40cf5274d5bc7601dd846b6244d8a176302d9d30b4424f2b8ba6635110e44439328ea8d4e205588159a3731aacce8b52f12d408d63339408ea1d4f0b93c66558cd6844ccd875713 ++
      wordBlock 18 18 0x354013c2d559db3300d4c03615bd8a1158d1d41d0b4402ee94d440359d8e4453ac7538804f5995880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m1546.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x850aa1a1a90bd4902e25e48a11d2a870aba3300ccc429440b9195b480752d64501cd463151d394843530b610ae8686e1c2a87356201d883d6223488bda402b900ce4ac9932b495aa25e4c981c26c752231499cd295c4b5994c2e90bc6442a92b34942c250b89a1e298d4c5ab46579281988bd64232298c4ab1d318cd195c470b94673872ba2a1d ++
      wordBlock 18 11 0x9ba249d324cd126648c99344d9923648933644c92a0714231⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m2518.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 59 0xc9902a070991626e824cd025c489990300cd2260499d9295b4b5914073509c2102e8686e1cd288bda2a1b900ce4280913224a1b246a0999428460c502481c1295c501c14c2e842a220f08aa3640a8903c244ca92a34942e256b097942ac60c42b499d52c60519c2423390bca4ac8932a09a1c4b1961cac90bc0aba5318cd1c2e51d2e1c2e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m2518.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 59 0x24cd132441126044999423193340979226440a01d2a460aba4316a5102e4807522604b591427051d254840530b6101e8734a201d88bda44c892b264cad2446095aa28461295c4b1994c2e903c242f19132a4acd250b895ac25c40979426c609b1e2ac61181e498d526704a07529598734242f292b20a6312ae85467287350aa1d465721cae⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m2518.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 57 0xc9134499a248d264589ba04899527489122e4cd025c4899902ae91195b481d523604a56d2c6451d25495b84bda1cd28b2b640ab913224a89932b64cd225c4c999428460c50231c4d11584719923614b1994070842a222818aa3640a8903c244ca92a349b1826c78ab18499c126754b5864cab256a0ab194a5614672872b242f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m2518.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 59 0xc9103244cc71025e48991028074aba4440b923604a56d2d6451d2610ae852a216d68734a201d88a0222f4912224ac9256a8999428460c71344561295c530ba10a8902a242f19132a4acd932b8942e256b09710268789b18298d4ab184607926354a07529594b5821a1e872a222f590bca4a88932aca6312ae85295851d28aa1d51d2e1cae⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m2518.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x31c44c9103264e448931c42448b25e48991028474aa1c300cd102e48d812d64501cd4749530b6102e852a21c2a88076448892a2495aa25e4ca11844561215848d8526734a57210a888a0640a8930b8942c25c409a1e2ac61195e498d5281d4a5652d618687a1ca8888d64232908ce4a88932a24cab26870c632465614632930a8aba5519ce1c2e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m2518.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0xb0bc52674530a591aa652b9988666999ca8ea8bd6c273b344d167646069195b4b591463151d3991ab66649999366991a0766a991aa896ae8dada5706b5c84372649c99372a2690f6a446e911da5b5a9c64a744aa0f6a9326a4cda9416c4c9b133522314a8752d6666111c5aa72a36c502b19cd281d530ad4632642baa11db01cd1c2e51d2daba5 ++
      wordBlock 18 11 0x1274c66e89136664999a26469235c489a5c4aa264a89d14231⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m2518.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0x471819a6666e81c273a5c42a275440b926764b59142705256d95a8709c1c5a87210dc880726429716a744aa073a847aa260a8bc2a445a9322a918ab192c2f0b1b2926734a5712a65530b9ca8db19cd195e499c126754b1814c2b646b1aba0470b12c65519c99990701ce911ea81d6c073b1321195c470b9474b646a199946ae95c070a745ac0f0 ++
      wordBlock 18 2 0x52d6e9712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m2518.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨16,
      wordBlock 18 58 0x46d8193a046d611d6066e81c4aba5c42a2f5b03c6cd134b191463651d25495b656a19dac689c1aba4709c1c990a446e96d6a89c2a4c9a9336ac64b03d6c0f6b046ec270b1326c4cd4a8754c2e72a36a2f14607926704a07529594b581aba04656126314b19590ae66641c0ab72a2ea0f5470b9474b646a1aba5706a29cd6a8462c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m2518.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 18 60 0xb244142314718195ac669819a66a5c42a2f5b03c6cd104ad852d6451d25999266e91aba4709c1ca89a54029716a744aa11ea8982a2f0a9336c2f0b1326c6f248d85295c4a8752c66530b9c5aa72a36a2f1ab199181e498d526704a07529594b1814670646b1aa60498c54672642ba911ea83d6c4c8470b99994701c29118a745aa118b03c2c4ca ++
      wordBlock 18 3 0x1c489a5c4ac6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m2518.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨18,
      wordBlock 18 60 0xa5c491d6049d2191aa669819a6668e95c5aba5c42cd13470a92b594b0b5474952d2d4c2d652a1999368981a2706b695c4887264dca89a44769500a5c5a9910a744aa11ba8982a2f0a9406a505b0bc2c6f2b34491c664a8752c66716a92635499c1281d4a5652d60519c1c072706a91958706adca8ba447aa11db132146336ae969d16a8462c0f0 ++
      wordBlock 18 2 0xa4c1a96f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m2518.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨19,
      wordBlock 18 60 0x46d791d60499d12748646a99a666aa2296d4a5c42c0f1b0bcacd104656d26764b591467651d25495a5256d4b4b642ad94a8662019ba4681d9a8806ae91c488712a1c99272a269076a446e9500a734aa500a9406a6f1ab192c4c94a5712d66530b9a3a1716aaa2f1ab19ac6734a5652d60a84651c2c72a2ec073470b94673642a1c0a8a8462c4ca ++
      wordBlock 18 10 0x49d31926668e91a4806922296d2a8992a2f4656a9a844⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m2518.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨20,
      wordBlock 18 60 0x656a91c60646aaa275b03c6cd13470a91c2d4b5914749530b591ad656a1999266e91a27068e81c48872641c9927264e911ba51029d12a8982a270a9416a6f1ab192c075b046ec270b1102c4c948d85295c4a875a3a172a36a2f1499c1281d4a5652c604b5854c2b6ae81463251d294c2a681d5c1aba8476ac65465714633646a19994a81c2c070 ++
      wordBlock 18 6 0x46d891a6066e8993a0a49829712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m2518.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨21,
      wordBlock 18 60 0x66e81a3a5712ae9710a645aa265a89d6cd13459d9195b489c12b594b191467651d25495b52d2d91ad656a1a2706aa25aba4716a1c8427220dc99072a269500a5c5a9c64a744aa11ba8982a2f0a9322ac64b0bc2c6f2b34491c664a9952c66499c126754b58191ac465612958519c99990702adca8ba447aa07551d2d91a86ae969118a745ac0f0 ++
      wordBlock 18 5 0x29712b1c4d1d604ad619a66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m2518.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨22,
      wordBlock 18 59 0x296d2656aac713475814b48656b1aa88a5c42a2f5b03c6c2f2b3442cd13458d91b5c4b591474952d2d94a86ae91c4a872649ca89a446e9500a5b5a9cd2a7356a4cda9402c11bb1326c6f24a5712a1d530b9aa8d72a36a2f14607926354a07529594b5812d6151d21ca88465612631642b9c0ab72a2d1c2e51d2d90a8666529118a735aa118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m2518.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨23,
      wordBlock 18 55 0x29712a8bd11c60646a99a606699a9710b03c6cd13470a92c2d4b5914749530b59993689c1aba4709c1c8407264e9500a5c5a9910a744aa2f0a9322a6f1b0bc2c4c9b1bc91c6648d85295c4a8752c66716aaa2f1498d526704a0752c60530adaa60519c9c1aba447a9cd4a8475195c518cdaba5701c29118a745ac0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible29Modes.m2518.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨24,
      wordBlock 18 60 0x6499a9712a89d11d60646a99a666aa229446a5c42cd10459d92c2d4b591474952d2d94a86664999936a991c1ad71221c4a872649ca89a44769c64a744a9d15a81cea500a9406ac64b01d92361499cd295c4a8752d6666111c5aaa719aac66b140ac673498d5281d4a5652d6051d22a119465612958518c9c07372a2ec073470b990a86ae96a118 ++
      wordBlock 18 3 0x2c710b34454b49⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible29Modes.m2518.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨25,
      wordBlock 18 60 0xb0bc51c60669999ba0709cea275b03c6c2f2440b922604b59147495256d95a866649c488716a1c843726429076a5102a260a89c2a6f1ab192c076b09c2c440b1326c6f24a5712a65530b9a3a1716a9ca8da719aac66465792670499d529594b1812d616ae81ca88ab1811c2c4b1959990701cea075b01cd195c470b9467351d2d91a8681c1aba5 ++
      wordBlock 18 3 0x113666499a96d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible29Modes.m2518.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨26,
      wordBlock 18 58 0x44981a3a4a5c4995aa66e82a2f5b03c51c2a489812c64518c595a866649a2706ae91c99372a26911ba5b5a9c64a744aa0f6a8982a270a9326a505ab192c0f6b09c2c4404611126334a8752a65716a9ca8da8bc5181e499c1281d4b1814670530adaba072a212c65518c990ae66642a11d470b94633646a199946ae969cd6a81c2c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible29Modes.m2518.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨27,
      wordBlock 18 58 0x6499a9712a644aa274471819a6066999c273a5c42a2f54b591463152d2d9a646a991c0ae709c1c8407210dca89a54029716a64629c64a744aa2f0a9336c2f0b1326c6cab1bc926734a5712a1d4b5994c2e66111aa8da8bc6ac66b19cd195e498d526704a0652c60519c1aa60519c990aea83d6c073470b9474b701c29118a745aa118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible29Modes.m2518.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨42,
      wordBlock 18 60 0x6648199306d7023640933425ad0b69444c91256c49921264c4b4b842ba128685b5a1a1b870aa1cd5883d6223488bda26f18a86e2a1c8b2b6402b900ce42f692b26911ba5b5a9c64a83daa11ba9326ac64b03d6c4c9056a8295c0ae9442f111d2e1a1d918ce4acd932baac66b140ac6730657a4c2b870b2a11db01cc195c08bc61cae8a8769cd6 ++
      wordBlock 18 5 0x1b66a5c4a9912868681366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible29Modes.m2518.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨43,
      wordBlock 18 55 0x2c6c804e8018d209320295b1256c499012d2e16d68734a223488bda2a1ca5c5a9d12a81cea445aa462ac64b1b28295c0ae94474b842a220f08aa3640f0918ce4a8d930baac66b19cc15ac06358195e08e94454b90bca4ac8932a015a80664022f008e8042f01132045a8868721cac90bc2911ea81d6c073a745ac0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible29Modes.m2518.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨44,
      wordBlock 18 51 0x1ba08aa22cd1304e8025481256c4b4b85b5a201d90bda4cada446e96d6a64429918a9336a501aa462ac64b03d6c0f6b046ec270b13342ba510bc4474b842a242f191a2e4cae0635822f50a56622f592a2015a8066402958115221cac8a866a0f5ab194199408d8622f18a8769cd6a8462c070⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible29Modes.m2518.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨45,
      wordBlock 18 60 0x12d269712a644ac6f111bc22ac8932a423a4093342ba1116a448d0842ba128685b5a1cd2880762cad90bda4ac9932b69716a64429cd5a847aa260a9322a4c9a9402a6f1aa462c4c9b1bcacd12056a8295c10bc61a1d883c240f090bc64acda6352ac6606358295910bca4ac8ab18018d010bc222f0a447aa0f506570454a8a8769d16a83c2c0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible29Modes.m2518.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨46,
      wordBlock 18 58 0x8ab2019920952025ad0b6944549123404b4b84a0214a885b5a1cd2880762c2d900ce46caa54029716a64429918a7456a11ba9322a500a9406a918056a82ba5842a220f0903c24633ab19818d608e94295910bc8454b116ae2235908ce4ca8932ac18d008bc023600a56042f01152242f092a2e911ea84762a1da44629d16a8462c0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible29Modes.m2518.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨47,
      wordBlock 18 60 0xa9b3296d4a5c429d1304d8013660664823a409522102e852a21a1b888da228089bc62a1b8a8722ac9908da46ca92b269076a446e9910a81daa500a9406a918ab192c076b1326ccd2056a8295c10bc4474b842a24c2ea719aac66056b0195e0a564454b8687a1ca8908ce42f2932ac195808d802958115224a8ba7352c073870ba9118a8462c4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible29Modes.m2518.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨48,
      wordBlock 18 60 0x85b4a9712a644a2a88b344c13a00664845ad1264e1cd288076228088bd226f18a86e2ac992b264cada446e9d12a7456a4c9a9416ac64b01d6c11bb1326c6f2b344815aa0a5702ba510bc610a88687640a890bc6463392a34295910bca1ca8888d6423392a224aca930aea0f1ab18015a80664023a0116a21caca7352a11dab1941994a81c2c070 ++
      wordBlock 18 2 0x6e822688⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible29Modes.m2518.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨49,
      wordBlock 18 54 0x89a362ac8b344c13a0063482548096b445491256c499012d2e128484bda16d68734a22f68b2b640ab91bca4a89a5c5a9918a744aa11ba9322a918ab192c6f20ae94474b842a220f08aa364a8d0635823a50a56442f21152e1ca892b2015a80656022f00a5604548872b24a8ba447aa075ab1941994a745ac0f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible29Modes.m2518.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1546 : BetaIrreducible29Modes.m1546.Ranked models[3]! BetaPrefixes.p33 10 12 :=
  ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1))

theorem span2518 : BetaIrreducible29Modes.m2518.Ranked models[3]! BetaPrefixes.p331 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible29Rows10
