module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows8

def input0 : Chunk := ⟨24,
      wordBlock 18 60 0x2c8d8ba2334e10d58538e10e3a4398393943555255c1559035660ecf44b50b5d75536caddb44b6d642c0b8b5002e408bba42f688bdaa35400d71237650e5003a40932664e1013b614f191503354911601d5a1016b4c5ad7330adcca033364cd2a73902d4a035712d8a036300dad30b30034c00dd9538079302b4d1013b6355101601e5891b3b63 ++
      wordBlock 18 60 0x3446cea0b3b6b130764f095515b56d655b5b56d916344ccd133aa1d6d275b4cd6d675b5bd6d8d540d2c0ccd01d380b9303354075602eced2f3ca52d8d8e5ad39e29367655d456c2dcda275133d5d4760add8d13670a2f694d91036448e9033a460e91b4c9813364549195270549db3485cd4035902d64436488d94036900da40f6918da56f6a89 ++
      wordBlock 18 8 0x394a332b0581bb37322f0973133d4274b982⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m4788.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨0,
      wordBlock 18 60 0x498394c158688e2c648b592448d93054a19d29034ab6131220c792441791910475912918505cd4813843ba1226889822ac98ad86427091bc894a9253a4a6f22a669291a4a6694374853a61b59909d24374936b095ad25c489a1b298d8ab9c31034c5ad3183918134656d2636519d94c2d8889a22f68a88e4c2d26e70ca0b4585927718b0964cea ++
      wordBlock 18 11 0x14d9486d8626ca2644c9a2329838ca8932b251912466492266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m3330.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨1,
      wordBlock 18 60 0x900d642c6252a09ba42aa84ab59300cd1d644b695417351bc947328489a12c686d721c6c889822270900ce427090a024cd2252a496d126d64ada2336b116d146d6527324b68943745315214a986d662da290dd24c6c256b49a1b2a86caba4316b5195b498d9295b4b5914636888da2a2331cc91656461411858471512c2588a822aa18b0962ca5 ++
      wordBlock 18 20 0x32440c913448994d12851a094812a60895852688ca01e300d4c4a946449191348079222648d9140358a9922c64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m3330.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨3,
      wordBlock 18 60 0x4983a2274252a09ba429634aae131220c500458d9191049d25403351cca12b084b9a1c54875521d94882d6227089ac62a89909c24cd2252a494e929e2926f249cc92da2509d14d54853a61ae18b68a4b4c25e48a6362ae90c40d310b4c58d318d91953470b52676519d94c2d88b9a423690bda4ac9930b4c73288ac24a0b933a8cb8c45d462ce2 ++
      wordBlock 18 8 0x29221433052401490326648c4a9480cd2036⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m3330.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨7,
      wordBlock 18 60 0x9123494a826e909dac29614aa992ad64ada5304ccc488312a1191849d25291851bc949435256d4b4b84b1a16d686d721c54876b2209d889c242709334a4daa25b449a9926d64a70a2a468cb4c45b451b5949bc927324b6894c54852a616d18b68a4b4c931b24dac256b4c5ad499d9295b51d2622f631c28cb0b459591850471b222a08aa662ca5 ++
      wordBlock 18 24 0x29234a54129d24a8985230949105244d4cd28499a1384851a21ba425614991331234ca894644919134646922664a50e22668b19242c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m3330.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨8,
      wordBlock 18 60 0x913a49ba429634aa992ab84c48845b59203549bc527494a461402b51bc949435254e12e68755220359334894a9253a49a9926d64a6f229e28a91a4a4692ce25355214e986b862da292d30979226c6cab1b310b4c58d318d919534656d1c2d498d9295b518d94749870b61cad873aa223688b9a423692b264c2d31420c70a88ac0cb8c45d462ce2 ++
      wordBlock 18 8 0x2a26224c926649191a4a50e40359103644c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3330.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨10,
      wordBlock 18 60 0x8688e22748b1922d64900ba4c1528674aa9931220c792476b127494a46148135250d4b4b8489a2260889c22b61900ae427092d2c9a9929c28a91a2a668cb4c4a469299a509d1437452d32427490dd095ad25c489b1b2ac6cc42d318d918134656d1c2d498d92c644b5921a1b870b62226930b4961626e70c50832c2d161649dc528584b0962c25 ++
      wordBlock 18 15 0xc813849821c64875921b61240ac912b246749913266489a2328078ca89464491992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3330.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨14,
      wordBlock 18 60 0xb3651260e53055c5ada5c4aa276b1036c489b12351c6451bc94a0b536a99a646ad85c17372649ca0ba71929daca82d6a4c9a9bc6c6f249bc9291a50dd194a966d65c274a52a6cdac4604d1c2d498d92c644b591460e518d94c2d646b5999268179a0766a991c0b5706b6911ba44ae9d12a817aa11bab192c0764a1612c2566971a19d6a66a94e9 ++
      wordBlock 18 4 0x4688ea489536519b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3330.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨15,
      wordBlock 18 60 0x66e91a2a06ad85c173721429500a5b5a9910a76b2a260ab296ada5b0cc2c500b1bcac732b344916d146d6526f24b689427450dd14c54652a59aa166d65a982709d294a9a5b46a6f2ab68acc54b36b126364a06d2c644b591463668179aa5c6ae92a05ea81daa133ab192c06eb01d91850471512c25641b9985866971a858a41ba9468a71514c6c ++
      wordBlock 18 13 0x19b6148899226451bc5ab63700d5c5adb12a6c4ad4b69546f251cc9901e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m3330.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨16,
      wordBlock 18 60 0x51bc94a0b52d2d9468661019b5c66e91ab59711a1ca0b72c2dcb4ba51029daca8276a0b5a8982a468a9326a500ab296ada5b1bcac70a46d6526f24b6894b4c66a859b596a469a98272d3294a9ab68acdac470b526364a56d2c6451839909d6ae91c0b5706b5ca89a446ea0f6ab192c06e471b1906e68275a898a41ba90eea71b2c508531b294e9 ++
      wordBlock 18 16 0x449819260a9c29102b473a9260e500d5902b656b59982716b6991ab1036c4894b6954033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible2Modes.m3330.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨17,
      wordBlock 18 60 0xa44cea276b12b526f14ad854a0b66e91a8406aa25ab616b695c27072141c9927282dcb4ba54029656a8cc2a4c9a9402a6f1ab696c033b1222c732b344916d149bc927324b3894274531514d54652a5ada2a52a696d1a9ccac274470b52676518d94c2d642b59992681d9aba4701d9c0ada73aaa133b01d91656475519850a7152ccea45d45cb8c ++
      wordBlock 18 14 0x69222a488a9226a48d49e299b616a40aa6ca440ad2033498399953689d1ab63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible2Modes.m3330.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨18,
      wordBlock 18 60 0xa807aa27649bc52b5951bc94b4b640b9ab5971221c99272c2dcb4ba595aa09da9422c70ab1ccaccd245b4526f249cc9427452d314c5466d65c27472d31cb9c736b296d1a9bcaa91ab09d2cc54b36b1181b47055281b519d94c2d642759992706b5ca89a44ae9d12b01dac0f6458591656461411c5466141989868675a8986aa669528b1421a99a ++
      wordBlock 18 9 0x1270aa9c2919924a86d95ad6604d99126807a9712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible2Modes.m3330.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨19,
      wordBlock 18 60 0xb00d51a5c4719146ca521614b4b66991ab61700cdc17372201c89872649cb0ba5b5a9c64a7652a4c9a9402a508ab096ada5b1c2accd245b45291a4b3892da2535519b596a469ada2709d1ca5ca5b451953498d926764a06d2d64518d94771642759992681da911ba817aa11bb01d918584a1612c2564179a8586a261aa99a417ac50845d45cb8c ++
      wordBlock 18 18 0x6688ec09d649829260a9206a485b240e9481a9c291a1b4a86d46c96654dab5b6ad8dc035a4276a274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible2Modes.m3330.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨20,
      wordBlock 18 60 0x5305595ada5c4a9c2db12a6c58d489812b614b0b52da551b294b4b651a19ba468a81ab6172649c99a72d2ea19da8982a440a9326a528ab296ada5b1b2acd1245b45291a4a6692ce24b6894d54652a5a91a72e7294a94604d1c2d4a06d919d66649ab9c701b9c1ada446e912ba734aa11b45859aaa1a51a2c12bb14a11751531b1a99a72e32cc6c ++
      wordBlock 18 6 0x4ab85491072442c712a52051a1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible2Modes.m3330.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨21,
      wordBlock 18 60 0x66d719ba46ad65c46871221cb0b72d2e9500a5b5a9910a76b2a09da8982a508ab696c70ab334acd1245b451b5949bc9291a4b689427452d314c5466a859b596a469a982709d1cb4ca52a696d1a9ccaada2b3152cdac4656d26764a56d2c64706b6911ba81daa11bb01bac0f645959185047151906e66141a09d6a261aaa1a41ba9c6cb14214c6c ++
      wordBlock 18 13 0x148c2534499260a9c29226651bc595ad716b51b5c4ad652da551bc94b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible2Modes.m3330.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨22,
      wordBlock 18 60 0xb12a516d64b69546f25282d9b5c66e91ab61700adc88072261c99272c2dcb4ba52a29500a7652a09da82d6a4e9a9402a508ab696c033b1c2accd245b451b5949bc9291a4b6894d54652a59b596a469ada2a52a696d1a9bcaa91a4654d1c2d4a56d2d64518d94749530b5909d66649c0b5a446ec4e947551a09d6aa66c50845d459a9972e32ace2 ++
      wordBlock 18 12 0x4ab85cb5ca9c29260e500d9902b6654d9b1b6ad6dab5ca40aec035⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible2Modes.m3330.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨23,
      wordBlock 18 60 0x4807526f149d2546f252d2d9ba46ad85c02b704cdc85072649c99a72d2e9500a595aa4c9a9402ada5b1ccacd1245b4527324a469299a4b3892da2509d14c5453551a91a709d1cb9ca5b46a732b09d1181b470b526764b591467664675ab9c706b6912ba744aa076a846ec076458591850471519850686769528b14a2cd2a45d45a99a72e32ace2 ++
      wordBlock 18 8 0x4ab85a58d51bc595ad6807a9712a807aa276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible2Modes.m3330.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨24,
      wordBlock 18 60 0x6604dc035a5c4a9dada89d91a5c471911d6466991ab6171221c99272d2e9500a8676a260a9422ac25b1c2acd1246d65291a509d14b4c66d65c27472d32c274b36b11813470b526764a06d2c64518d94c2d646b5999268179a0766a991ab9c701d9c1ada44aea05ea81daa11bb01d92c2566971a19d6aa66905ea54a2c508b14a2cd2a66a65a99a ++
      wordBlock 18 10 0x4688d126466d86a70a464491a1b489912a234a9714c15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible2Modes.m3330.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨25,
      wordBlock 18 60 0xb12b6c5adb32b546ca5254d4b4b536a9946866e91a03568a81ab6172609c99272d2e9440a5b5a9daca9102a4c9ab296ada5b334916d14b3894d54652a59b596a609ada2709d1ca5ca52a6c274b36b119534656d26364a06d2d64518d991ad66649a05e6a972a05eb01bac076461611c6c4755127714b09598586a162906ea51a11751531b1cb8c ++
      wordBlock 18 9 0x2a485a5206a6ca488992a1b700d5c5adb00d6c4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible2Modes.m3330.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨26,
      wordBlock 18 60 0xa807ac40db1226c48d4765122604b69546f25282d9468661019ba468981a84072101c98272649c99a7282e9440a82d6a19da9102a4c9a94a2a6f1ab296c033b1bcacd1249bc9291a66a85a91a72e7294a9aa46918134606d1c15498d92c64518394c2d64675aa64701b9c0b5706b5ca89a446e912ba74491616471b19b9c68676c12b6a66a94e9 ++
      wordBlock 18 12 0x65615491052649926069616a488a92254d94b3651260e5305595ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible2Modes.m3330.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨27,
      wordBlock 18 60 0x51cc94a0b64079902e66991a8406aa25ab61705cdc48872141ca0ba595a96d6a6442a4c9a9402ac25b1222c6cab1ccacd1245b4526f249cc9427450dd14c54652a59b59709d294a9a5306a6f2b09d11c2d4a06d295b4b1912d64518d94c2d642b5a05e681d9c076702d69ceaa744aa05ea84ceac64b01dac0ee459591c54661619a5c6a16294e9 ++
      wordBlock 18 14 0xa92259b61a9b29191349839a01e6a88dab5b6ad8e9712a89dac4a9b12b6ccad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible2Modes.m3330.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨42,
      wordBlock 18 60 0x903ba448d91b3a902bb00d6c0b504d901b9c076b022600932429180ad8444881264a10ee86d721dac882d62ac98ad8646f2a8676a260a9bc6ac25b00aec488b344826f2136b21b5989bca427490dd24daca52a6a91a0656c199208bd823641132445ad8686e1c158889a2a23908da912ba73aaa05eab192c076a417accea053a4299a10dd294e9 ++
      wordBlock 18 12 0x12440491387592248da92361b6189b2acd940644e1a23902b640b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible2Modes.m3330.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨43,
      wordBlock 18 60 0xa1602b6110cc048d21260a1b5c871b21dac900ce42809334a96d6a61429dacab096aca5ab696c033b1bcac732b344814c105b441b5909bc828c210e1214a985b461aa186d662da290dd24daca530696d1a9ccaada2b315015ad0634822f608e9045ad8889a22368a86e42f6932b6a05eab19222a08aa862ca5a41ba9468a71b2c13310dd2cc6c ++
      wordBlock 18 16 0x1214049101244e1b64905cc19130ae922b63900d640ad90b1a46f6b00d416d6076b024c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible2Modes.m3330.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨44,
      wordBlock 18 60 0xb1036c48d04e9014680898024c90961428980a4602b591142046f2843ba20b5889822ac992d2e9440a76b2a035a9326a508ab296c02bb1bcac70a05504298212d304dac86a8626f28b68a4b4c0656c42f61132445ad870b62236908da4a8992b264c2da83daac64b01bac0f6b132622a08aa662aa190ac24a0ba41ba9468a71b2c508053a6cc6c ++
      wordBlock 18 9 0x1ba412c2e9840a9b28191b91236902bb00d6c0b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible2Modes.m3330.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨45,
      wordBlock 18 60 0xab842b61126484b4b840ba12b084b9a1d548765220b589ac62a8992d2e4cd2a61429d94a80d6ada5b00aec033b1222c6ca0530426f20a308427412e321ae18b68a427492d324b8ca52a6a6f2b09d2cc540654c199208b9842f6116361cea88b9a42f6930b64cada73aaa076a84ce22b08ab8642b09282e90eeb04ceccea053a62ce2a53a6ace2 ++
      wordBlock 18 10 0xa9220278a0644e46f6a44ce9cadb30b41910093a4258d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible2Modes.m3330.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨46,
      wordBlock 18 60 0x950425490a260291811420452812308499212d2e16d686d721c54876b2201d882762280900ae428092d2e4cd2a407a96d6a6142a09da8676a508b09c2c6f2b1ccaccd20530416d106d6426f2109d0434485b46427492d3296d1a9ccacc54b36b015ad0664842f6116b622f690bda4c2da44ae9cd2a744aa076b01da2a99a54a2c5080a66a1a99 ++
      wordBlock 18 22 0x88d104b0b89222248989236a489a9236a8c20644e102b8807a4c15a40ae9c2da806ea01eb1306cc2d05b58185006e701dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible2Modes.m3330.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨47,
      wordBlock 18 60 0x4dd022700a26029180ab844270126484b4b84b9a1a5c86d721d5487652209d912224b4b9334a9858a71929d94a80d6a4c9aa162ada5b046ec270b1c2accd20550416d10a468434412d304b8c86b862da292d324b8ca5b46a91ab09d019920a56c458d8686e2226888da22e68a86e9cd2a817aa076a846ec0768aa66905eb14221a998b38aace2 ++
      wordBlock 18 16 0x49801ba4a49801ae1b3650191a0646c22768688e2b5b91236991aa89d2a276b00d412e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible2Modes.m3330.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨48,
      wordBlock 18 60 0x8ad8e40ad93056902bb16341b9c0ab8449921266a128084a8212e6871b21d9490a024b4b9334a901ea76b2a01da91a2a4c9a94a2aca5b00aec6cab334acd12052a4175112e304dac86a864b4c92e324c6c056b418d20654c22e608e9044c9116b61a1b872b622e68a86e4cada446ea11bb01ba22a08aa86906ea51a29c6c0a66a2ce2ab38acc6c ++
      wordBlock 18 7 0x2cc15b24424d54b36501913112a610ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible2Modes.m3330.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨49,
      wordBlock 18 60 0xa4602b5910cc0450812348498212d2e12a085b5a1b5c876b2209d909c24b4b9334a96d6a6142a09da9422ada5b1bcac732b334acd120530416d106d64291a0b688427410e104b4c852a616d186a862da292d3294c1a5b46a6f2b3152cdac056b423a40a56c42f6116b622f690bda4cada81daac64b01ba22a08aa66906ea51a29c6cb1422cc6c ++
      wordBlock 18 15 0x1ba412c2ec850b230a4c54aa308191306468191b0899a2266902b416d6076b02898⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible2Modes.m3330.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨50,
      wordBlock 18 60 0x12d2e102e84b9a16d686d721d548765220b58b6964b4b9334a9918a7652a035a9326a508a9bc6a918b00aec033b046ec70ab334816d106d64291a12d304b8c86b862da292d324b8ca52a418d20654c22e608bd823640a56c42f6113a4458d870b6223688b9a423692a264ac9932b69ceab03ba2a998ab8690eeb33a814e986a662ce2a53a6ace2 ++
      wordBlock 18 11 0x1ba40646e902bb00d6c0b5b1036cc2db32b429180ab842b61⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible2Modes.m3330.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span4788 : BetaIrreducible2Modes.m4788.Ranked models[3]! BetaPrefixes.p33 11 12 :=
  (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0)

theorem span3330 : BetaIrreducible2Modes.m3330.Ranked models[3]! BetaPrefixes.p331 0 29 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible2Rows8
