module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible10Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible10Rows5

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x5654d5c445715166ca59d3168405a409691a5b0756c445b5316d5c6c0b9b06e6c2a5b1ad6e101b8806e6a9ba646e999ba816ea85bb616ee89d033741d9d8407640dd99276a05db9478075e08d78275e19d7a101e91a7a971ea897ad72b02eac19ab0eead102b446ad306b4e9ad402bc64af38ad033b41d2d113b5102d4f1b7112dd13b7652e11b ++
      wordBlock 18 36 0x7856dea1b7aa21eb4b7ad6deb9aad2b6b528ad6b6bc60af2b6bda5b51d2dd10b9076e508b9616e58dbb235362e4d99939024f0b53d614f6893daa558d95674559d956d155d4557715604d5833561015943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible10Modes.m849.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x1654c599218d1063841923465491953065851963468c21a328695b1a608699a8c91a32668ca023a818eb863b618f2a63ce28f3aa3daa948ce5244949d2528094bda5af19765262809a86e6a899ab2a6c1d9b236b02eac19ab06eac3bab440ad206b4a9ad306b4e9af3aad033b41dad113b5102dc44b7346dd13b7652e01db846ee48db9326ed1a ++
      wordBlock 18 33 0x688094ac25d549aa226d5cac0b6e08db8276e19db9036ec5cbb236ed0a0c91832660cb1832e60ce8835410d6b438c20e408398214910534414dd053941530455411634459031644c5943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible10Modes.m849.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0x6e201b8816e609b9aa6e999baa16ed85bba2740cdd07676101d8807644dd99276911da7476e51e08d78275e19d7a101e8857a469e99a7ad31eb5c7ae32b02eac19ab06ead2a6b4c1ad3a6b500af192bce2af3aad033b444ed440b53c6d500b744edd94b9102e500bb32b302ecc2a73280ccc033681cdaa73761d40cf5113d4d135374d82776300 ++
      wordBlock 18 26 0x7a161eb5b7ae6ab528af6b6d0d6b9076e585b9636ec1dcc89b32c6ccb9b52b0d4d535636d5b5b56f6d5c435774d852f6318d8c6b66886c1b9b840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible10Modes.m849.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0x1650c595316648624418d7064851923464c91953065851963469021a56c69821a66a32468ca023a818ea863ae18f0b63ca98f2b63ce28f3aa3da28f6aa5233948da5244949d2528096a065ad196bc65cd1976526a1b9aa266aca9b0766c8dcc0bb30a9cc91b3266cdd875033d444f5133d491356b1d5c4b5751d5dc7608dd8277615bd9c2b674c ++
      wordBlock 18 26 0x8eb9a3c259aa226b8c9ae733066cdcab5036d43db5636d59d35710d9a2032c60d30434e90d50435ad0e40839820e6a852f61530454f11640c5913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible10Modes.m849.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x368ccdb0336c4cdb9439214e48d39400e58d39b28e70a3a86ceb1a3ac6ceb8c3ae7136664dd8538404f0b53d614f6893daa559d1567655b4556f155d4557715604d58405650d5953571115c545765166ca59d3168405a56d6c1d5b5316d5ccc2b73246cc99b3300ccc0b3681d40cf5113d44cf5244d49d35280d8237609dd89136689d9a3766ca ++
      wordBlock 18 26 0x39324ea895a1616943cc58732e6d41d35076d454f52b0d9a20b4812d2a4b5002d6b4b62e2de88b7aa2ed84bba22ee90d4813540cd63635bc4d794⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible10Modes.m849.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x90dcc942d26e509b9c29074aa1e2ac6caba4316b4c635328cd162e4656d1c2b49d8527714a06d467651d2548335252e122e872b61cd288bda4236932b64cca933a8946e259589a5e299d8aa642a99926b54a2752ca551a25468d86c6e1d128744e433392c2e4d2b25b589b5c32d2d16d649bc52da5536aa1b5c8b6964daa250b9281d908ce4c2b ++
      wordBlock 18 18 0x253b8a6b531224c4c931a34c6c94644919924744d1d924a6754d2b84eb21a5e8899223648a99a2b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible10Modes.m1578.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 58 0x88a74ab634664a236390dcc979229cc0c508314a1185e471411d5c498d92c1d4b5914c6888a96422b92b3a4c88932b4946c26978a676311a126b04a26146a8522214cad86c6e23188b462433392c2e4d28252a096d626d70c6ca31bc8cb4b463591d944a4612da551b2a1b5c876b223a58b6964b4b268792c60932a0a67051a221d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible10Modes.m1578.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0x92d24979229074a5a529cc0aba431c20c78a32e291856461792d64518d9474984aa222b08aa662ae18b286423692a264ca9251b8965626970a660299d918a849ad52ca151a3546a852222231888cc24332934a896d62ad64c68831b28c6f232b291794463591918476b126f151b2a1b5c876521dac889822d61250b8971025e512635519c242f2 ++
      wordBlock 18 7 0xa59d521a21298319a2432832b24cb49⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible10Modes.m1578.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 60 0x49bda4dad25e48a73031e29185e471512d64531a21a9888ad62aa192b264cad251b0a676311a0ca7049ac128984a2652ca551aa14cad86c6e2d1890cc2433292c2c94a825b58ab593152cc6ca32d2d16d6463591d944a46146ca51bca1d94889c223a58ad862da592d2c97102ac60c42b460792c60888d64a88299c0c67051a214ca886c621d10 ++
      wordBlock 18 1 0x9b5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible10Modes.m1578.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨8,
      wordBlock 18 60 0x29694a7a52ae90c52b328cd185847551482b521c21a988a86e2aa08aa862ae1928ce4ac9932a4946e259589a5c299d0a676311a0c470329c118a849ad528984a2652ca151a361b1086c6e4b0a92c2e4d2a252a096d626d70a6f12ad84c54b31b28caca32d2d16d645e51191049bc5291851bc94daa876522a608ad662d6192d2e4daa310ad2635 ++
      wordBlock 18 5 0x148688acc094ee8b5909792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible10Modes.m1578.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨10,
      wordBlock 18 60 0x8b58c9b9426e70aba43142cca3346161195b4a0d528584a1c12c25520ce122e84b5a1a98870ae1cad8734a2a988aa822aa18b076423690bda4ac9933a89a5e291c0aa662a9c0c468311c118984a2752ca55222148a8532b61b108744e433392c224d2a934ac94a82ad64ab613152ccb4b4644129188a9822b618b6964b4b936a89a1e26c60c42b ++
      wordBlock 18 10 0x84bba22e631325199247649299d534ae13ac88d922b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible10Modes.m1578.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨14,
      wordBlock 18 60 0x66c6dab6472c2e9d92ab295195b519d948335252d90ad666499995681d1a0996a675c076702a6905ea446a911ba51ba94eea744a9d13a81d2a11bb04cec4c9b133acd2b472b526b14a2752ca551a25468d532b590d666349c0ca703a9c8f2a8586a559b052ecd4b45b5926f14b695902e668799b5c68075a159700cdcb4ba50baa01da80d6ada5 ++
      wordBlock 18 5 0x1c93368385c0e94646d9913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible10Modes.m1578.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨15,
      wordBlock 18 60 0x6a87aa41db00d92c25518d94c2d66649aba4701d9c87072222911ba81d2a076b01dac133b11a2c508b14a2cc68522214cad643b99ad6683d9c0f672329c8f2a5572a15bab592c14b45b591918474411d94476b12da551b29902e64571981e66441a918700adc03372d2e901ea40ba94a8a56b29d94ab696c02bb12a12c60519c191ac51a2198d6 ++
      wordBlock 18 4 0x6a3d9aae649bd94730⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible10Modes.m1578.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨16,
      wordBlock 18 58 0xb14cecdad4a1c14636530b54c6866a61aa986aa81c0ad721c2c076b133ac52b4a2652ca051a354c88532b590ee6a3c5aae1703d9cac9a5572a561ab59116d6464411918474411d94476b126f14b695901e640b99910664619b1868075a9186ad66901ea40ba942ea52a295aca7652a01da80d6ada5498d69d10a83c54ca8a8566c54b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible10Modes.m1578.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨17,
      wordBlock 18 60 0x518d94749666499b9c68675aba4701d9c0ad721c1ca8972e2a905ea51ba94eea81daac64ab386c0f6b132516a849ad528984b285468d51aa146b0723c9cac972bca9d5ca8586ad64b152516d645c411794464411918476b1291851b294daa640799910664619b5c680d5a9186ad86901ea50ba9d94a8076a035b36a92d6166359a0f172b2aa159 ++
      wordBlock 18 5 0x1a8f649e954732a9695281e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible10Modes.m1578.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨18,
      wordBlock 18 57 0x2a5304a0d59995682d5aa706aa61aaa1702b69d13a91c2c133b1326c50bb14ad1cad4a2754cad6a3c5aaf172329cac9a456ea15ba9566c17345b5917104635919184a4612da551b29981e664419b1868075a0356a461ab61700adc03372d2e94a8a8076a035ab696c033b10aec488b12a2cdaa460792670519c14c2b51a2198d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible10Modes.m1578.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨19,
      wordBlock 18 60 0x66a61aa996aa829d12a81d2c076b04cec4c9b142ec52b462a126b14a26128994b2854689532a590ee66b59a0f66a3c5aae172b25caf2a9566ad6445e511910464611d94476b126f151b2946f2536a9902e664419918668799b1866d71a9186ad85c02b700cdcb4ba407a902ea46b294a8a76529dacb00cec488b36a929596a981ca88a4572ad61 ++
      wordBlock 18 7 0x128b070339aa1eb00d9281b520cd4870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible10Modes.m1578.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨20,
      wordBlock 18 60 0x5252d4d4b642b5999266655a0b56a275a99d72a25cb8aa446a911ba71429c6ca91c2a518b04cec508b14a2cc684a2752ca151a254c88532b598d26ab85aaf170329c8f272b26915bab566ad64b052ec173b352d1794474411dac49bc52da551b2946f268075a0356a075ab59700ce94a8a56b2a035ab696c033b1222cc2b4b1812d61706aa9d10 ++
      wordBlock 18 9 0x1c933a94c1902d6644dab64705ce9d92499d14833⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible10Modes.m1578.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨21,
      wordBlock 18 60 0xab096cdad458b9185e470b526764b0954636520ad4833530b59856666499a986aa61aaa1729c29c50a7152a470a93c6c470b1326c50bb31a2cd2845aa12ca5532b5a8f16abc5c8ca723c9cac9a5572a559a9586ad6445b591910474411d94476b129184b695981e66c61ab6172d2e94a8a56b29ca8ab696c42b460794670a744146886635ac54b ++
      wordBlock 18 9 0x2a5304a3c5470851c29473051cc947aa6a86ea435⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible10Modes.m1578.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨22,
      wordBlock 18 60 0xa9695281b518d9483366a61aaa06aa85aba4706b5cb8aa53ba9d12a91c2c076b14ad28984a2652ca151a25468d5222190d6643b9a8f16ab85c0f672b25caf2a7572ad6445b591910464611d94476b126f151b29901e640b9991066c619b5c68075a0356a461ab61a407a902ea52a29d94a8076a035b36a926354a566a0f172b2aa159ab586c54b ++
      wordBlock 18 3 0x127a551c299b10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible10Modes.m1578.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨23,
      wordBlock 18 57 0x1a8f65252d99926a991aaa172a26911ba744ec12bb04cecd2b45aa126b14a2752ca5522a14cad6ab85aaf170329cac9a456ea15bab592c14bb05cecd4b45b59171045e511918476b12da5536a9981e66441991866d71a01d680d5a9186ad65ab61a7652a01da80d6ada5b00aec033b36a9181e4a0754670b03c9468866359caca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible10Modes.m1578.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 18 58 0xa70b5287066a61aaa06aa86a076b01dac132b04cec50bb14ad1cad4a27548a8532b590d6643b998d266b59a0f66a3c5aae172b26a561b352d19104646129184b6954daa640b99910668799b1866d71a01d6a461ab59700adc03372d2e901ea40ba91aca52a2a01da80d6ada5b06aac42bb1222c4a84a07529596a981ca88a4572c54b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible10Modes.m1578.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨25,
      wordBlock 18 60 0x45d511c2d499d19a5e681d1aa646aa65aaa16ae92911ba7142a074a83daa518ab386ad18b01dac133b11a2c508b14a2cc68b33aacd2a4b2954c88532b590d6643b99ad6683d9aae172b26955ca856ead64b052d1794474411dac49bc52da551b2946f2640b99a1e6ad65ab61700adc03372d2e901ea40ba94a8a56b29dacab696c02bb12212d61 ++
      wordBlock 18 8 0x51cc947aa66c69aa1e705ce9d92b00dac5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible10Modes.m1578.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨26,
      wordBlock 18 60 0x4b5914676520cd494b5352d999268275a0b568695c0a9702b6905ea446e94eea7142a11ba91c2c076b04aec133b11a2c4c9b1422cccab34ad289d51a25468d532214cad6435990ee70329c8ca723ca955ca7572a171a9586ad64b05cecd4b45b591dac49bc52da564079902e68075a81da50ba94a8a56b29d94a8076ada5b12212c60a7442a159 ++
      wordBlock 18 4 0x724cdc0e96644e9d92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible10Modes.m1578.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨27,
      wordBlock 18 60 0xa9696c4adb16b526764a079999266e71a099682d5a19d6a991aa666ae92911ba51ba94eea81d2a11bb01dac12bb04cec4c945aa118a849ad5289851a354888522a19ad67232aa559a9586c14b45b5917104646126f151bc9902e664419918668799b5c68075a918700adc03372d2e901ea40ba942ea8076a035460792635499c1467051a2198d6 ++
      wordBlock 18 6 0x6a3d9aae6703a5ab636ad92a1a5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible10Modes.m1578.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨42,
      wordBlock 18 60 0xa46729d92a82d6a1a5b02a6c4a9b12b413ac0656c199206654236408e9025590a56c299d10dcc44c91133848f21252e12d6872b622f68a87a2c258b2964ccaa417a906ca435a911aa446e946ea744ea074a81daa11bb01dac12ab04c8142d0a06c283586c6e1d128744e433392c2ea161b052ecd4b8b6964b4b936aa902eab6961a1e930ac142e ++
      wordBlock 18 7 0x2a49d0899044891123444a9112b64276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible10Modes.m1578.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨43,
      wordBlock 18 60 0x12628199208d8c43731232a1ad692b3a4c88a417a90d6a43ba911ba71529c6ca81daa0f6b04aec468b1422cc68090d4281e108ac442d86c6e1d288ac6e433392c2e955ca856ead64b052ec173052a01910064602260109c04488876521dac8898222708b696427092d2e901ea52a295aca72a2c02bb122018d608e961a1e888d64233a7440181e ++
      wordBlock 18 2 0xb3634199a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible10Modes.m1578.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨44,
      wordBlock 18 60 0x936b6c4330a3c445ad8abc64cada417a9c54a71b29d18a81dac076b133ac50bb14aecc6805078241d090d44235110cc482b120ce1b1b90cc24d28a55729d5ca9586ad64052a01910064602260109c044a8876b222708ad862c608b696427092d2e94a8a56b29ca8ab696c488b12a023a50a564454b888d64a88a7442a0f1050b8442b86c621d10 ++
      wordBlock 18 1 0x2cd8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible10Modes.m1578.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨45,
      wordBlock 18 60 0xb32a414ee056b419920956425a5113244549116b6122e88a8222b08aa864a8992b26905ea51ba9c54a71b29cd2a81daac64ab386c076b33a8121e050b422360907424350a078423684c421b1a8744a231888cc2433292c2a9d54a7572a5590644022600a460427086d721d94876b222708ad864270936aaa035b36a818d692b2aa0f10607aa159 ++
      wordBlock 18 15 0x259d12628221e84ca24328122222d64a764aa09da82d6a19da8696c036b1236c4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible10Modes.m1578.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨46,
      wordBlock 18 59 0x48680617a9d9206648299d8686e2a988aa822aa18b0764a33932b6911ba91c2c133b11a2c470048b8142b060b8283586c6e1d128744e233090cca4b0892c2e4d2a934ae915ba9566ad63b05cecd4b052a02260089c042701122044a8889c22b618b696427092d2e94a8a80d6ada5b06aac42bb12a018d60a564454bb03c8181e0a074442b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible10Modes.m1578.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span849 : BetaIrreducible10Modes.m849.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))

theorem span1578 : BetaIrreducible10Modes.m1578.Ranked models[3]! BetaPrefixes.p331 0 25 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible10Rows5
