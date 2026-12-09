module

public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible20Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible20Rows30

def input0 : Chunk := ⟨16,
      wordBlock 18 60 0x662619910664619998682d5aba4701d5c0b3706b5cb4ba407a902ea43ba911ba7152c0f5b04aec133b12a2c4c9b1335160e45b3928504a5412c15531959b8c6a441caa372d8e9488a5422ad95458d92c2d525619840669919ba4682b5a8406a201aa8972101c8807264290f6a51029500a9116a4cda9402c11bb11011958498c52c65681d6a0f5 ++
      wordBlock 18 10 0x51b454609b13a695884650148505254d1dac518c59858⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible20Modes.m1306.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x518c5474964079906e64279985866441999266e71a0356aa85ab596ad85aba4702b5ca89a407a902ea54a2a01da80d6a076a847ac4e8b31aacd2a45839174a49845275149e4528d04a4419b4c66e31a8506a441cba1a5422cce2b3689163649d25495a641d998406a101c8407210a90f6a51029500a9102a500b1102c500519c94d62a5322cc62 ++
      wordBlock 18 15 0x1ca2151d45ab4c51826c429b12a52d544b651cb6152341491072142a5084a4612d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible20Modes.m1306.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨18,
      wordBlock 18 60 0x470b52c254b69598986664da03568675ab596ad85c0b372e2e905ea41baa01da80d6a11bab696c033b11a2c4e8b14a116ce49d4528d04a44129504b6559a8b6a141a91072d8e9488a5422cda249d252c2d5206d484252561907666101a1ad6a101a8806aa25c840a43da9440a5402a440a9406a505b1102c50046561c0ab706ae911e72e8e94c8 ++
      wordBlock 18 7 0x1160a4650148d05254ea50d464611c2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible20Modes.m1306.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨19,
      wordBlock 18 60 0x49bc52d6464079906e6626199926ae65aba4702cdcb4ba407a902ea41ba911ba54a29cd2a81daa11bab192c02bb00cec06bb12a2c4c9b14a2ccea4583926d149c4527914a441295066a2da91072e869488a5422acd4458d927495206d484352569907666201a88072201c992a5402a4c9a9402a5014656129586ae85c073702ad174e53589ca63 ++
      wordBlock 18 10 0x6a83146d16ad31ab8c666692c14ab65129407214ea508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible20Modes.m1306.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨20,
      wordBlock 18 60 0x470a92771646b5985866261999866d719b9c682d5ab996ae91c02b700cdcb8ba446e95a8a72b29cd2a73b29daca80d6a11bab696c02bb00cec12bb04cec488b12a2c4c9b33a9174a49b452850536899b8c6a1429488ab656cc654759127494b0b5481a5206d984066e91a0ad6a101a8807264a9440a9102c440681d5c1ab53589a99072e8ead15 ++
      wordBlock 18 13 0x146d151d45ab4ca7689477145b2a95885240dc850a5415181a46161195a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible20Modes.m1306.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨21,
      wordBlock 18 60 0x6a661aba4702cdc1ad72d2e905ea846ec0f6b11a2c4e8b14a2c5a845b3928d04a44129504b6559b8c6a441cb63a52229508ab156ad95b338927495210949585256d907666101988066991a1ad6a101a88072101c84272201c883726429076a5102a4c8a9402a501b046ec440b1402cd1246561295866641a07572a2e911ea81d6ac656a64294c8 ++
      wordBlock 18 10 0x474a9194052341495372141906e646b5989866661a0b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible20Modes.m1306.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨22,
      wordBlock 18 60 0x4b5914631536a9901e662619992680d5aba4702cdcb4ba407a911ba54a2a01da80d6ace5b03dac12bb04cec4a8b33aacdaa4583916ce45d2927914a4412950536899a8b66e31a91072a8dcb6372e869488a53369508b338916364759127494b0b5495a66201a0ad6a201aa897220dc992a43da9500a9402a501b14011958498c529586ae86acd5 ++
      wordBlock 18 14 0xb160546d16ad3146096666ac429ab65119004a50149035244d4953a94211dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible20Modes.m1306.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨23,
      wordBlock 18 60 0xa718aa50d460691918465691c2a4b59191ad666499b5c680d5a8586ae65aba4700cdcb8ba417a9528a7456a01da80d6a11ba84d6ada5b00cec468b13a2c508b14a116ce45d2927514a34129104b6559b4c6a441a993a54211d6449d252c2d5206d907666101a1ad6a101c840a51029500a9102a500a9416c440518c94672706ae911ea7351cba3 ++
      wordBlock 18 9 0x147516ad3147714b551cb6152341490372141c913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible20Modes.m1306.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨24,
      wordBlock 18 60 0x4b695901e641b9989866649a035702cdcb8ba407a902ea41ba94a8a54a29d12a7456a01da80d6a073a81daa11bab192ada5b00aec076b06aec508b14a2cdaa4583929504b0552d15530899a8b6a64e9488a54211d6449d25481b5210d907666201a880722029500a9406a505b140119584a5614c2a701cdc0ab706aec07345d39ca6372e8ead15 ++
      wordBlock 18 7 0x1ab4c6666aac544a501c898a94352d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible20Modes.m1306.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨25,
      wordBlock 18 60 0x4a56d901e661419858662619998682d5ab996ae91c02b700cdcb4ba407a95a8a734a9ceca76b2a05da81ceada5b00aec033b12a2c4c9b16a2ccea4583926d172e869488ab352ad95b319516364759127495206d484352569984066201a0ad6a101a88072101c880726429076a5102a440a93252c6566641a0756ae85174e535899a8c6a641ca63 ++
      wordBlock 18 6 0x51b45ab4ca76892d54a5621c853⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible20Modes.m1306.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨26,
      wordBlock 18 60 0x518c591ad661619898666619b9c682d5aba4700adc033701d5cb8ba43ba911da56a29d12a76b2a01da846ec02bb03d6c12bb04cec4a8b1326c5a84583916ce49b452d95536899b8c6a1429488b319516364b0b5481b661019a64686b5a8406a201aa8972101c880a5102a445a9336a505b046ec440498c52c65642b99990706aea07572e8ead15 ++
      wordBlock 18 9 0x1190251b469da24646a95887214116d6460691c2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible20Modes.m1306.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨27,
      wordBlock 18 60 0x4a56d2d64518d9474e64079909e645799858680d5a0766a161aa636a991c02b700cdc0ad702b9cb4ba407a902ea44ba9c54a734aa01da81daa11eab192c02bb00cec5084583926114a34129106a141a91072d8e9508b33892c2d5206d907666101a0ad6a101c8427210e9076a5102a440a9336a500b1102c500519c990aeb1321174e7298e94c8 ++
      wordBlock 18 10 0x6ad3146094b551caa15234149537214dc910a9236a508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible20Modes.m1306.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨42,
      wordBlock 18 60 0x1240c49131250c49838489a12468499a12a684b9a4286a93a415ad0664823640a56e1b5c870aa1cad8735622348aa662ae190bda4a8992b26901ea417a90aea446e9d12a846eac64ab696c02bb00cec06bb03dac12bb133414cd0a64c43668b0564a2392d8e4da204d9824cd096b4495b1264e123684a1a2ac98b2b69076a9416c0738b356ad15 ++
      wordBlock 18 13 0x190288910199a8ad72909ea76aa4aa104b1812e604d182485092342585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible20Modes.m1306.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨43,
      wordBlock 18 58 0xa7188427086d7222b088bda4b4b932b6901ea417aa05da81cea0f6a847ac02bb33aacd2a052222d9590a8243a09288e4a6392d8ecce204d9813a004e9025ad12340495b848da128084a1212f688a024a1ba5102a440a9322c440b1402ccd2056a018d00664023a010bc044c8116a21a1c90bc2911ea81d6ac65b132028d00a64294c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible20Modes.m1306.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨44,
      wordBlock 18 60 0xb10a449138489a13a00666242b0a407a902ea43ba9c54b03d6c12bb04cec4a8b1336c528052222d959098243a092a8e4b63a5222cc6504e8013a4093342548096a025ad848da128684bda22808aa262cad90a029440a54029c64a9102a500b046ec440b140019580664023600a5604548116a21cac92a2ea075a83d6ac6505520299010e822cd5 ++
      wordBlock 18 1 0x2c0b3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible20Modes.m1306.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨45,
      wordBlock 18 60 0x921612a6a9420195a06648227008d9045a986d722b598b3964a89930b64cada407a902ea417a9528a734aa035a81daa11eab396c0f5b11a2c528b34a82910109822c159098242e09368a9508b368812f404e9048d0125684992848da12868aa262cada41da9440a9102a500b1102c50008bc042f088bc22a19b132014c80a3422cd5a5322cc62 ++
      wordBlock 18 5 0x21da28ad72aca5b10a64ba1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible20Modes.m1306.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨46,
      wordBlock 18 56 0x84a801993112a045ad8ad66905ea41ba90eea52a2a01da81daa0f6ab696c02bb13a0299386a2e2d95909824a2392a8e4b63a54202548096b448d01264e128084bc212f688a024280a41da9440a9102a4c8a9416c11bb1102c50006340195808bc023600a56042f01152222f090bc24a8ba447814c80552028d0a5322ad15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible20Modes.m1306.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨47,
      wordBlock 18 60 0x646022f410dc044a8116a61cd2888d222b088bd22a1b8a8722b618ae864daaa407a902ea417a906ea446e9528a81daa11bab192c02bb00cec06bb12a2c4c9b14a2ccea0a440295086a2e4a2392a8e4d629368a9488ab352cce204d982548096a4495b1264a123684a0222808aa2642809286e9500a9326a50006560295887352c073055204360 ++
      wordBlock 18 11 0x29ce292e8449131266a122684a82a481a9306c05bb120014a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible20Modes.m1306.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨48,
      wordBlock 18 60 0x109c21b5c870aa227088ac22b598ae862c259282e4ac9933aa9d12a7652a01da80d6a11bb00aec033b01d6c12bb11a2c4a8b33a814880562042608b3522d959288e4ba39358a9488b338812f404e8013a4096a4495a1264e128084a1212f488a022ac990a024a1b9334a9440a9102a4c9a9416c440056a0199008e821cac87352a11d0a642ad15 ++
      wordBlock 18 10 0x8708a1d628764a4b618498213a0b1200195a0666022f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible20Modes.m1306.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨49,
      wordBlock 18 55 0x29c62a417a9c54a83dac133b31aaccea8b656426090e824aa39338aac55ab65413a004e9025480952425ad12340495b84a02128484bda22808aa262cad9334a9076a51029c64a9102a4c8a9402c11bb1102c500056a018d00656022f008e80295810bc04548116a24a8ba447aa07505320299010d821a8ca5322cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible20Modes.m1306.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨50,
      wordBlock 18 60 0x8489a12a684b1a12e6b12001918066482370116a61d94876b242b0932b64daaa407a90eea52a29528a734a9d94a76b2a01db03dac133b12a2c4cdb14a2ccea05220291086a2e2c1592a8e4d62a522294cd04bd024cd0952025a984a1a12f688a022cad90a024cd2a9326a500a9406c11b0656023600a560454892a2ea0f50552043608b356acd5 ++
      wordBlock 18 9 0x4581a768aaca5b02cec429928864ba104b984943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible20Modes.m1306.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨51,
      wordBlock 18 60 0x65681992089c045a9116b61b5c870aa1c2d889c222e08a86e2b598ad862da5933aa905ea51a29cd2a8076a035a81daada5b00aec468b14a02993109821b4c8b65642e09288e4ba3a5422acd4b368813a40952425a9123422ac98b0b69076a51029500a9102a500b1102c500b334822f010bc044c8930aa911eb132014c80a3421acca5322ad15 ++
      wordBlock 18 7 0x19428768a2b5c0a10212c6a943415ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible20Modes.m1306.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨52,
      wordBlock 18 60 0x8dc04370116b61b5c88ac22b618b0962da590ac2901ea40ba905ea41ba911ba54a2a01da80d6a073a846ea135ab192ada5b00aec06bb02aec133b1222c5280522029100a540299386a2e2d959288e4a6392a8e4b639368aad95095202549096b4495812648499384a02228090a029076a5402a5050656023600a560454892a2ec073055204360 ++
      wordBlock 18 12 0x8768a9da2ab15029408489a12469364aa50db12001918066481993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible20Modes.m1306.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨53,
      wordBlock 18 60 0xa9304199808bd0427086d721cd2888da22b088bd22a1b8ad664ac992d2e4ceaa407a902ea417a9cd2a8176a073b00aec488b12a2c4c9b33aacdaa0522015888b3522d95909824a2392d8e9488ab352ad9504bd0136604e8013a4096a4495a1264a123684a02128488a022ac98b2b64280a5102a44508e8045a8870b29cd4a81d6c0730a64043a0 ++
      wordBlock 18 3 0x29cea8489a13a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible20Modes.m1306.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨54,
      wordBlock 18 60 0x8489a12a684b1a12e6b12001998109c045ad86a7222b088bda2a998b39642b092b264cada407a90eea744a9d94a8076a11bb00aec075b04aec4a8b1326c4cd052201588109822d9590a824a23a522013a0096a025ad1264e128484a1a12f688a024280a43da9440a7192a440a9416c11bb110015a8066421caca81d6a0f5a8474299010e822cd5 ++
      wordBlock 18 1 0x24ae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible20Modes.m1306.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨55,
      wordBlock 18 60 0xa9422c05b089c023660a56c4270888d22a9992d2e4cada407a902ea417a9528a734aa076ab396c02bb11a2c4e8b14a2cceab34a829101098042e086d322c1590b824a239298e4b63a5422cce204d9848d0848da128684bda2a898b2b64a1ba51029c64a9102a500b140018d008bc042f0113221c2ca447aa0f5b132014c80a34294c8ab356cc62 ++
      wordBlock 18 7 0x18588ad7024851254e12a690b029c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible20Modes.m1306.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨98,
      wordBlock 18 57 0x1ab4ca768b46d164079902e64579999268075a0356ae8e901ea40ba906ea73569d12a80d6a073a846eac64ab396c02bb00cec1abb1326c4cdc40bb10adc4477201dc80d7209dc83d72135c8d932366d00af4033d02bb4133d1a259b4cb368b26d17210ea505c4a1990ae706aec073c457b211d7298dcba3ab356ad15c5a3b174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible20Modes.m1306.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨99,
      wordBlock 18 55 0x342e066162c468b13a2c508b14a2c5a8c42b7215ec8ac322f0c8cc32364d00af40add05cf46cad1c29a8506a441cb63a52229508ab656cce2c5b3b170ec9c599ba4686b5a8807210dc880726429076a43da9440a5402a445a9322a500b11031280c4a131300c8a03415bd0c01a075a447b115e66a31a9907298e94c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible20Modes.m1306.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨101,
      wordBlock 18 60 0x680d5a8586ae66905ea76b2a01da847ac0f6b11a2c4e8b14a3101ec80772035c8277211ec89832364c9dc740add0bc34330d1a27468ed1b2b470ad1d27477266d31a8506a441cba1a5422cce2c5d2b26d1d09819076661019ba4682b5a84072101c8427264a90f6a5102a440a9336a500b1402cd12c4a1b1300c8c0190aea447aa0f5a5323168e ++
      wordBlock 18 10 0x6ae32c429d1dc5cb61d0b81c850a9422ac2d661619b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible20Modes.m1306.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨105,
      wordBlock 18 56 0x662619958a417ac468b13a2c5a8c8ac32330c8dc3412b6a141a91072d8e9488a5422ad95b338b16cec5c3b2751d098342a0641d9a0ad686b5a88072109c8837264290f6a51029500a7192a445a9322a501b046ec440b344b1280c4a131306c4d832280c8c032689d056f4280d0c019990681d6911ea81d5a990a53234360⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible20Modes.m1306.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1306 : BetaIrreducible20Modes.m1306.Ranked models[3]! BetaPrefixes.p331 8 38 :=
  (((((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible20Rows30
