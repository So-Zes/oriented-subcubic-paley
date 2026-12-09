module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible0Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible0Rows8

def input0 : Chunk := ⟨24,
      wordBlock 18 60 0x5991b3d02cf44b6c8ddb40b6d12db5336d5cdb590b02e2d400b5ad2e408bda2358d8d91339400e9023a469302e4e1013b614f0b5503354911527456101601d5891167495a101695b5ad333300ccd933481ce40b5300d5207615bd8c03648dda40b691adad30e21e550d75c852cc00d035348d8dd9538c01302b4ed8d5035551033b63cf5935d12 ++
      wordBlock 18 60 0x2c0d8d11b3b6b130765456d564656d675b4bd6d675b5bd6d70e22e550775c8d2c0ccd19534c40e02e4c0cd316354075602e2d8d8b7a2368ccdb1336e50dba4396b536765b0b56d4cd444f5681d82b7670236440d9923a40d32605491952705ad256b595ad6f3485cd2a35910d92236903dad276b592c8b8bb0334e50e3a44d585382b55525642d ++
      wordBlock 18 10 0x2d0d4e9aa5a0acd21e4d0d5347035074e62e57075662e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible0Modes.m4806.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x466a9206648d914035840ae22648b572408d9033a44c9252a0991026e90a1a52ad84c6f2320acc9aa44d71226049d2529185052d46f28435a1dac893c62b61909c2448893348a6f22a468ad1a509d14a74852a616a9256b497aa2686caba4310d4c5ad460ad26364a56d2d5c51d261cd28887a42f692bc64c2d290d5162e47571482b8487a2c1d ++
      wordBlock 18 15 0xa4882923549105244e126084998cd9446d8626ca2444c999228078c48932bc51912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible0Modes.m3348.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x889d22a648b1922d64900d644a9252a0991026e90a01d29584ab59312a0c50031c49121e448b9135c458d919104759122604ad854daa84e521dac8898222708ad862c8591bc896d129bc8ada245b451b594b6894a745311214a985b461b59909d095ad2686c9b1b2ae90c6364a0ce221e8a86e422e90bda4c2d932b4a5a5328cd4833521c212d6 ++
      wordBlock 18 20 0x32440c9925240d4910524494992849821c6446d86439493110999228078c035312a4caf146449201e488792364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible0Modes.m3348.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x252a0a4f129bc4a7612ad84c488320cccb4b461c119104b695414b51eaa1d94890d624f189bc62ac98b236402b900ce427092d2c96a926b44cb9445b454274852a626f28b32a2da2250b49b13310b4c5ad498d926664a0cd462e519d947498734a22f690bda4a8993234962e26e50a43531ea9162e49d852870520ce12d693328a7a2535321ad1 ++
      wordBlock 18 17 0x220ce29220aa895240149035244224c94b3289992312a4c6f1440ad1833464494036910b646f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible0Modes.m3348.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0x26440c48831e48c833448b91910471911d64489812b594b6961dac88982241d8aa262ac98ad66448891bca4b4b252a496d126d64a7022a468ada232d3116d14a3c9291a4b689427452d314c44536b214a985b461a8186d662da2909d24b4c2507495ad2686c9b1b2ac6cc636498d926764a0cd295b90bda4c2d29074a5a5520cd494b848ba12d6 ++
      wordBlock 18 19 0xa4882aa24c9104498149105244a12608719224882a0ccc4a932a25191246469422e889d22c649132496d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible0Modes.m3348.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0x910d644c9252a0c488440b91666471912918500ad403351bc947aa52d2d4cca840ba1d94890762435893c62ac98ad662c8d900ae4a1b25b44cb9445d8526f24b68a26f28b32a4b4c2507495ad25ea89a1b26c4c9b1b298d8aa1b2ae90c435316b4c62e4656d263649999281b51d261cd28a86c9b9429075162e49d85494b93328a7a2535321ad1 ++
      wordBlock 18 12 0x292221c644b32a14f1312a5102b4646a102d8507620f6900d640f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible0Modes.m3348.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0x488792236489992364840ae2264889d22d5c9122644c9264409ba428694ab6131220c9aa32c0d121e44d711840476b12035523294daa8435a2a89909c244889334895592b468cb4c509d14dac86d664274929d24b4c936b0941d2686c9b1b2ae91182b47075295b4b5721a1b872b61cd28887a2a1b92a264c2d29074a518328cd494b8487a2c1d ++
      wordBlock 18 19 0xa4882aa0549105244a1260849991b6186d84902b2444c982b300d4c54932a2518d24644919aa474691dad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible0Modes.m3348.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 60 0x7065695ada833aa266b00d6c489b12b51dac528cd9b5c66e91ab61700adc14b71221c82b7264a9318a52a29daca8696a4c9ab076c113b1bcacd1249bc9291a4b4694a74652a59b59a52a6c274b36b1181b460ad1c1d498d92676518b94749530b5919566649a0666a991aba4a444e911ba819aa11b458b92c1d68695c9aaa91c2c470729d2ad1a ++
      wordBlock 18 12 0x524429260a922526ca66d8518d2473491d124a991902b68079ab63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible0Modes.m3348.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0x464411b5c471912da5521014a33536a99394669919b5c676b1a46069695c84072649ca33a419a9310a5b5a9910a71129c64a76b2a318a9402c500b36a916d146d6526f24b6894a745311194a966d65c3aca52a696d1a9bcac274470b52c644b5914636530b5999268199a0766a991aba4a446ea066a81daa11bab192c076520cd487068695ca74 ++
      wordBlock 18 18 0x51e494910b0c42c712b24499b6170e51221e48991a01e6ac6dc035716b69712a899ac4ad4487916d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible0Modes.m3348.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨16,
      wordBlock 18 60 0x471911d64476b126f14ad652da551bc948ca64eb19b5c68235a46069695a8406a221aa896ad65cb4ba40ba9460a64629c44a71929daca9326a918ab696c500b1b291b5949bc9291a4b6894b4c5311194a966a059b596a469c3ac72911cb4ca52a6a6f2aa46acc44498d991ad701d9c08d706b5ca89a81dac076b0339162e5252dc888a9462c470 ++
      wordBlock 18 20 0x6558512604499126c9649819460a9226a48d49b2a9481440ad1a1b500d546c9640ad9b1b716b6c489b1236c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible0Modes.m3348.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 18 60 0x464411d9449bc546f251ea94b4b53329987067651a08d6aa25ab616b695c83372649cb4ba40ba9310a52a29910a7192a4c9ab696c02bb1b2acd1245b4526f2652a5ada2709d1cb94a52a694f1a5b46a8f2ab32926364999928334b1912d64518b94676646b59992681d9c076702b6c076b03dac4f1458b92870521c19b946a1c1c870b11c14d4c ++
      wordBlock 18 21 0x1a488a591a9666a9222a48966d86a70251bc595ad66c4da2746a0cdab63716b6a0cea89dac489b1236c4a9b12b51870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible0Modes.m3348.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨18,
      wordBlock 18 60 0xb1236ccad45b591dac49bc52b5951bc94b4b64e519b5c6a221aa816ad65c82b72649cb4ba4b5a9310a9326a500a9bc6c113b1462c6f2b344916d146d6526f24a3c9291a4b469427466d65a91a709d1cb4c736b296d1a9bcac2744606d182b470751c2d498d9281b4a0cd4636646559992a444e911ba744a9d1aa846d2c1d662a1a87072222a518 ++
      wordBlock 18 18 0x4ab26c195a9226a48da5206a8ca51bc5911366449991368079ab5b7065690ada5c4aa01ea89dac489⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible0Modes.m3348.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨19,
      wordBlock 18 60 0x45b591c644ad654840528cd4b4b53329901e641999840669919b5c67651a0356a101a8886aa25ab59709c1c840728cdcb4ba419a96d6a9326a500b1462c6cab344916d145d851b594a4692da2509d14a7466a059b5972911cb94a5b46acca49999281b4b191a066681d9aa74701da911ba819aa076a83daa11bab192c07666e529518b33294d4c ++
      wordBlock 18 23 0x11163469d12af1a4982a48966d851a1b4a8cd4035640759a1b66c4dab1b6ad6e9712a646aa274a89dac035b1226c48db3235121e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible0Modes.m3348.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨20,
      wordBlock 18 60 0xb12a6c4adb16b5122e459991c44471914b4b533294daa64aa193ac66991a46069695aa896ad85ada570aa1c99272d2e94a8a71929dacab696c113b1b2acd12b36a916d14a4692d1a6a469a9aa70eb1cb94a52a696d1ab32aad02b3111181b460ad1c1d49999281b4b1914c2d642b59992666aa9113a446e9d1aa846d1d5c4b076a460b33294d4c ++
      wordBlock 18 20 0xa9a26c19549b25491072442c71266d869481b365146ce656b5991b6656dc5ad7323695ada5c4a9dada807ac02e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible0Modes.m3348.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨21,
      wordBlock 18 60 0x45b591910471111d64476b12b5951bc94b4b64eb19b5c676b1a46069695a8886aa25ab596b695c83372649cb4ba4c4296d6a64429c44a76b2a41da9326a6f1ab696c6f2b23cacd02b36a916d146d6526f24a4692da252d3194a966a059b596a469cb4ca52a696d1aa46ac274b36b11c2d4b1914636530b5999272a254833521c1c888a9182a518 ++
      wordBlock 18 19 0x12ac9b19199260651829646a9226a48d70e52a7026644dc5ada72b6a676b1226c48db12b6c676b32b5122e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible0Modes.m3348.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨22,
      wordBlock 18 60 0xb00d6c489b1236c4ad4765126f14ad6546f252d2d4cca66d719d9468235a8406a221ab596b695c47072101cb4ba40ba9918a7652a4c9ab696c500b344916d145d851b5949bc9291a652a59a8166d65a91a72e5294a9a5b46a6f2ab689263649999281b4b191462e518d991ad701d9c08d706b6a076b01dac0f6458b9494b66e52a518b11c14d4c ++
      wordBlock 18 12 0xa599aa489a92359b61a5205102b51bc5902b66c6dab63716b6a666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible0Modes.m3348.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨23,
      wordBlock 18 60 0xb19daccad45b594b4b533299a64689c1aa896ad85ada5709c1c82b7264a9310a76b2a6f1ab076ada5b09c2c6f2b344916d145d8526f24b46942746a469a9aa6b689c27472e51cdaca5b45182b4656d1c1d470b526364999926764a06d2c64518d94749530b59195646b599926a9929113a446ea11b49d852870520cd98a866e51c87053532ad1a ++
      wordBlock 18 17 0x2a681a9a26c195b1c0ac71266d86a7a251bc5995b6ad8e90ada5c4a9cada89daa666a99dac0ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible0Modes.m3348.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨24,
      wordBlock 18 60 0xa8bdac035b1226c48db32b5121e509c14a33669919ba46a101a8886aa25ab61700adc82b72649ca33a76b2a1a5a8982a440a9326ac1db044ec518b334acdaa46d65291a4b4694274529d14b4c536b19a8166d65a9aa72911181b460ad1c1d470b5281b642b59992666a9a06672a269113a446ea066a846d2c1d68695c888a5462a518729d2ad1a ++
      wordBlock 18 19 0x14ac9469929260a92259b61463491a1b473491d124a8cd2a64640ad91136ad8dc195a40ae90ada46b6a276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible0Modes.m3348.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨25,
      wordBlock 18 60 0x44879122e459992c2d500cd4270528cd4cca536a9906664eb194a8669919b5c676519dac680d5a46069695aa896ad65c4a8728cdcb4ba419a9daca89c2a318ab696c500b1b2acd02b344916d145d851b594b6894274529d19b5970eb1cb94a52a696d1ab3291c2d499992c6468199a076a446ea076a83daa11bab192c07666e52a46053531ca74 ++
      wordBlock 18 18 0xa9a25916365182c71266d86a7a24686d221e4a8cda01e6ac6dab5ba56b69712b00d6c4adb30b6cc8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible0Modes.m3348.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨26,
      wordBlock 18 60 0xa76b6c035b1226c4ad471911d64476b1274951bc992a864eb1a26069181a47069695c47071221c82b7264a9460a71129c64a76b2a4c9b044ec6f2b344926f24a4692d1a4b68994a96a469c3aca52a6ada2b3112cdac460ad1c1d499d92c644b591462e518d94749530b5919566649c07670235c1ada444e911ba81daa11b4b07690d6a9182c470 ++
      wordBlock 18 19 0x1491053649926065181a561a9226a48d49b294d94a520518d24734946f1656b5995b68079a3a470655c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible0Modes.m3348.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨27,
      wordBlock 18 60 0x46441226049bc52b5951b2947aa521014a3364199987066d719ba468235ab61700adc14b71221c84072649ca33a419a9310a4c6294a8a5b5a9910a8696a318a9326c6cab23c916d1529d194a966d6694a9a5b46a6f2aa3cac274498d92833518b94749646b5a0666a991aba4701d9c08d702b6911ba819aa076a846ec076458b948706a1c1ca74 ++
      wordBlock 18 20 0x49b254910a922526ca66d8519924a9919b1b68079a1636a8cdab63716b69712a644aa0cea899ac489b1236c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible0Modes.m3348.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨42,
      wordBlock 18 60 0x9023640ad9033a46cea40ae9c2da806ea033b00d6c08db30b6ccad04d9022600932444701264a10d686d721dac8ad86402b912224cd2a64429daca8696a4c9b00aec4a8b334acd1206d6426f20a4684274136b214a986d664daca52a6a6f2056b4195b0664819aa0a56c42f6116b61c1d8887a4af1a444e9cd2a819aa076b01d824f1a435aad1a ++
      wordBlock 18 17 0x220ce12440491386d921ba4892341b6186d8626ca93652cd940644c191b0ae92102b8ad8e2ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible0Modes.m3348.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨43,
      wordBlock 18 60 0x918048701264a16d686d722b6191bca9066a64429c64a76b2a01da9696ada5b1bcac870b23cacd02055841b5910d70439485b461b598b68a4a74936b294a9a5b46a6f2aa3caad02ab68ac274b311015ad0634822f608e9042f6116b61a1b870b6221e8a86e2a3390bda4af1932b6a066ab19012d60958425a5123ca122e84aa212d690aa2a460 ++
      wordBlock 18 19 0x1b1b124404913b2102c910b244e1b6190e5019130ae922b5b8ad8e2b648ae92403591bda901b089802318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible0Modes.m3348.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨44,
      wordBlock 18 60 0xa70b69dada80cea0ceb00d6c08db10d6c48d08980246084eb21b5c876b2226088a022a818aa262b598b696403391bca9460a71129c64a9326a918b00aec8ca0558428ca0b6884b4c85aa61a8189bca4b4c936b294a9a9bcaa91a056b4195b0a56c44f11152445ad92a264cada83daac64b01dac0ceb132413ac093c425590969448ca84aa043ac ++
      wordBlock 18 16 0x8833812461240e1364871921d640a408191a0646e102b8ad6e40359023640ad91236902b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible0Modes.m3348.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨45,
      wordBlock 18 60 0xb12b41b940932426f10a1c02b6111ea84b4b84a0216d6880d622808aa262b618b236402b900ce4280a40ba96d6a7192a435aa1c2ada5b00aec4a8b1bcac870b23cacd1205b441ad109e88427410e5214a985aa62da2909d24b4ca52a6a8f2ab32aada2056b442f6113c445ad88bda42f6932369cd2a81dac076b03d81394123ca12d60a3ca1ad1 ++
      wordBlock 18 16 0x88338248806d8426ca12e502274840ae10ad8ad8e408d902b646f6a40aea0cea999ac02d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible0Modes.m3348.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨46,
      wordBlock 18 60 0x62a024c90a46216d6876b222808aa062a89900ae4b4b9334a9310a9102a4c9a9bc6a870ab076c02bb1102c6f2b21c2c8cab344acdaa05b4428ca10e504b4c85b461a8186d6626f2909d24b4ca5b46a6f2aa3cacdac0656c19aa0a56c44c9870b61cd288bda42f6932b69113a734a9d12b132412d609564494b84b5a90d6a946015590a3caad1a ++
      wordBlock 18 17 0x490012440491389222248d93652a8cab365019130646e102b8807a2b5ba40ae9cada76b6a01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible0Modes.m3348.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨47,
      wordBlock 18 60 0xa406e901da646a9d95a80cea274b00d6cc8d05b581b940765024c90a4602af185b5a1b5c86e522b618b6964b4ba5b5a9c64a9076a4c9ab696c488b146016d106b4428ca0a4684274135321b598b32a4b4ca5b46a91aab32ac27408bd8235c0a56c42f68887a22f68a8ce42f692a264c8da819aa076b01d848ca8487a2af1a5462ccca055661ad1 ++
      wordBlock 18 14 0x49821b64a4982c84005d841b6112e52cd940646c2ba412bc62b5b8ad724035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible0Modes.m3348.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨48,
      wordBlock 18 60 0xa807ac02eb12a6cc2db32341b940918029181264a101e8435a128085b5a1d5c88a0222a88aa264b4ba71129c64a7652a5a5ab076ada5b1b2acd12052a4156106b4427a20a46829aa12d304d4c8b32a4b4ca52a6cdac056b4195b0a56e1c1d872b6422e932364cada444eac6404eb025610969449aa84aa242a8a435aa460b332843ac86b46ad1a ++
      wordBlock 18 13 0x2115b124404b9492e50191b842b62b63902b6901ba40ae9c2da76b6a01b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible0Modes.m3348.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨49,
      wordBlock 18 60 0xb1bd822600918216d6876b222608aa262ac98b69646f292d2e9910a71129c64a76b2a4c9a9696a870ab696c488b1bcac870b2328156105b4428ca10e504b4c85b461b598b68a427492d3294a9a5b46a6f2aa3caa91ab311015ad06348195b08bd844c9116b61c2d888da22f68a86e422e90bda4c2d04e5025590969448f21252e12a884b5aa518 ++
      wordBlock 18 13 0x49101244e1364b20ce4394aa32819130646e2b5b9123698d2a70b6c48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible0Modes.m3348.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨50,
      wordBlock 18 60 0xa40ae902da80cea0cea999ac02db00d6cc8d06e501d9409324291811eaa162e86d721b94876522a898ab262b598b69646f2a5b5a9918a7192a435b00aec6f205b441ad109bc828ca1353214a985aa62cca8b68a94a9aa46aacca056b4195b0a56c44c9113c445ad8734a4a89932369cd2a81dac076b03d824f10956448caa91c2c470b332a1ad1 ++
      wordBlock 18 16 0x8833a1b6406d844b9493652cd940646c2ba411bda102b842b620f68ad8e408d902b640f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible0Modes.m3348.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span4806 : BetaIrreducible0Modes.m4806.Ranked models[3]! BetaPrefixes.p33 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0)

theorem span3348 : BetaIrreducible0Modes.m3348.Ranked models[3]! BetaPrefixes.p331 0 29 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible0Rows8
