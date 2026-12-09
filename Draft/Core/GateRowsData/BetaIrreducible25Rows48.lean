module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows48

def input0 : Chunk := ⟨346,
      wordBlock 18 60 0x36c44db9336e8ce41d39400e5ad39e48eb193ac68eb1b4d8c936664d9d937494e1193c2d4f6895674559d957495606d58735644d599357111674959d3168435b0696c1c5b0756c2a5b0b16c2dcc59b3246cc99b3360ccd933681cdc473712d41cf511bd49135283d4c0f5681d5a27611ad85736244d8c0b635cd9a276712d9d30b501394155843 ++
      wordBlock 18 53 0x138352d0d4ba3635071595e2d694ba8139220ea8b4e6493da5560c95846566495c1c57649662a5a521694b5b6956daa5b6b73066cc1db314ecc9933305d41d35111d457b5246d49db608bd82af614bd85336283d9c14b4812d2a4b5052d8d8b7012de88b7aa2ed84d481358c8d6363686cda1c368ccdb01⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1084.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨347,
      wordBlock 18 60 0x36e50dba136e90e48539234ea1b3aa30eacc4dd29374e4dd9938404e1193c654f5853daa559d957915606d58335610158735656d5cd45765166ca59d25674c5a06d68435a115694a5a56d6c1c5b0b16c45cc0bb30adcc59b3246cc99b3280ccd935033d456f5234d49d3608dd82b7615ad8d70b5a92ee84d7914f5895843ccd9b5284d8a13674a ++
      wordBlock 18 40 0x390ad581e565796c2bd890cb6f135210e4883ab28eb4b4dbc53845561195992573455d635991568ca5a3496dadcc1db3236cca17515ed491b5684d5bcb574ed9a14b5a12d8d8b7912de48bb6135e48da1b36870da33368d0db91⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1084.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨348,
      wordBlock 18 60 0x35e50da1b368ccdb1336c6cdb9336e90e42d39214e48d39334e51d396b4e7023a864ea1a3aa30eb1b3ae9136314e0a938404e4093c644f1953da2558c956d15606d58405640d5993571115d945a10168455a4096c1a5b0ab302ecc2a730adccabb3302cda273702cdc4b5033d444f5274d4a1b5689d82b76302d9a34b4295a06b3286d4a13611d ++
      wordBlock 18 50 0x2ebc4d4864d9953d055635b3075cc997501ed4358ba312ee80e7aa3ac0d56d6563455d92598a969035a4156ccd5b6896daa5b6b16dadcc0a730f6cc8db3305cdbc750f1d43db56d6d82b36264d8c0f66882d204b5052d8b8b6312d8d8b7a22dea8bba22ee90d4813540cd63635b44d792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1084.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨349,
      wordBlock 18 60 0x4e4093c2d4f5915674559d9581b5610158735656d5c4459b29674c5a10168435a409695b5b0716c1d5b0b16c2d5b1096c625b1916d5ccc0bb30a9cc2b73166cc99b3364cdaa73712cdd9b5033d41cf515bd49135286d4c035306d5a075689d5c4b5716d823760add846b615cd89136285d8c0b66cad9c48b4294e1093c625610d6842cca1b3306 ++
      wordBlock 18 46 0x2ebc4db1e390af30f5d890cb4312d214ba312ea04bb0635418e4c83ac0956445652d5cd25a52f3076cc9933285d447b515ed4bdb631a2d204b5002d8a4b63135204d6d135c58da1b36870da31368ccda3439214e48d39334e6ca3a864eb1a4d8c536664d9d9374e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1084.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 58 0x306ad115e465792035520aa121c8687a20f5900ae403325064a7a22a468aba22b688c6344a0c92c1a509d14b4c5353214a986b461cd1888ca2a1a908b24a34256b4979226c6ca6362a870aba3310a4c5ad318c5181a4656d1c2a470b526764a56d4631519da1c2a87356223488bda2a1c90bda4cad498c54c2a250a4a632908d24c2c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m2380.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x481cd2766842b614ad240b89b1826c78c42b440b9115e465792270509c14670521c2102e848ba12ac87342403390aa24aca930ae4cca2a468c5ac318d126624a1c9427451d3222f290ab24a349323097122686ca6362a86caa1c316b4c6364656d295b4b591474e872b61cd2888d222f6932b495a825c58c5a84b19642f0499c92c62530b24a8c ++
      wordBlock 18 4 0x25478a1a5489d52875⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m2380.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x509d8911e25c40991826c789b94280d4a41d31ea9101e440b91d5c480d54270521ca10ae84aba1cd0883d622f5913224ac892b2a4cca25064a91a2ac68c5ac458a51959470a527624a1c92d5a51d3214a986b461cd192bd097922ae90c42d316a4c631318d926764b591467651d254c2d88bd242f6932b497162a865467287351295a4b58a4acc ++
      wordBlock 18 1 0x991e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m2380.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x2a46d215b509da10ad852b640f624478951826c789b942a4612075499d527614a1c147485252214a890aa24cab93328951926c44a91a2ac68c5ac4656526624a1c94274519d214a9872a622f290ab095ad2ac6caba4316b5195b499d9295b519d947498734a22f690bd895a825c58ab19316a119584a5614672872b222f090bc24a8b25c452c62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m2380.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 57 0x22af22846d102e460791d5c480d526355252a12ae852a21a1e88bd640ab90aa244a892a224cab9332895192ae88c5ac458a51c294b569474c5353214a98734622f292bd0942d25e489b1b298d8ab1b2ae90c42d316a4c631318d9195a470b526364a56d2d64518d94c2d8734a22f6932b4ab19465612958873524a8b256a642f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible25Modes.m2380.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 57 0x1195e4b582121c8687a2035888d640ab90aa244a8932ac951926c44a7a22a468aba22b688c42c318d119594a0c9427451d314b4c5353214a9872a622328a86a2c1a908b095ad25e489b1b298d8aa1c2ae8cc5ad46069195b470a91c2d499d9295b519d9474951d394c2d888d22236908d8ab194a5621c2c25c449b19298ca4234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible25Modes.m2380.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0xa54769712a899aac63b1b3ac6f6b3335195e520c9494b68695c873729ce96d6a9bc51819468652832509d1474c52d3194a96ae89c274729d296d1a7346a11ab09d1181a470a91c2d499d9295b4b591467651d394c2d646ad9993681cda0766a991aba3706b5ca89a446e911da744a9d15a83daa11bab192c0f5b13352631518c990aeb01cd281a ++
      wordBlock 18 1 0x1a276⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible25Modes.m2380.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0x689d9a3a46a99aa274a8bdac6f6465791b5c530ad9b94716a1c87372a229518a5c5a9d10a8982a465a91d6a518b03cac2f0b1b2accca499892872509d1474c52d314d4c681c9a8726a989ca74a83caa6f2ab46ac2744656d26764a56d2d6451d39a0766a98dc1ada744aa0f6a847aac64b01d6c0f6470b12c65519c99990701cea075b01cdca8c ++
      wordBlock 18 10 0x46d792875a547aa27548d91236649d9995ad66655a274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible25Modes.m2380.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0x46d6d2b6368e91c5ada744ea074a8bd926754ad854748521c14b4b66e51a3a06a1c1c8aba5b5aa260a9182a465a91c2a4f1a9462a519ab182c270465651c29509d14674652a5c1ac709d1ca74736b29711a7445195b470b526364a56d463651d254c2d642ad91ad706b5ca89a83daa11bab192c0f6b133519584b19590ae681d5c0abab195ca8c ++
      wordBlock 18 6 0x48d8da875712ae9318a5c42a6f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible25Modes.m2380.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0x64ab998ae716b2c6f4509d9c27671235ca8eb0bdac6f6b3335181e46d711d5c498d5276166e51c270721c29716a6442a460b1b2accca465651b59470a527624b56995a9681c9a8726ae89c1ac736b296d1a7346a6f2b03d2c2f4b13312676518c54676530b5a0766ae91c076702b5ca89a7356a0f6b13252631519c9aba1a7352a0f54a5692d62 ++
      wordBlock 18 1 0x1122e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible25Modes.m2380.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0xb1339276151d214833521c14b4b530ad94a868695c072709c1c4a8721c1c8887222dc8a872a229716a7442a260a9182a4f0a9476ac60ab475195946d652662652a5a8726ae8a9119a5c46a11aab469181a4656d1c2d499d9295b519d94749530b591ab646b59993681d9aba3701d9c1ad72a26911ba83daa11b4a561ca8ba447926724b18aac62 ++
      wordBlock 18 8 0x508ae931866655c276a744ea2f6a9bdac2f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible25Modes.m2380.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0xb11cdaa66a899aa276b19d9195e48d812d6151d21487352d2dc88b722adca7372a229518a7442a518a9bc6c6cab1bcaccca465651b5949d892d5a509d1474c52d3191a9656a5aba2709d1ca74a44669519a7446a0f2a9bcac2f4b333126764a56d2d64519d990ab66649a073681d9aba4a446e9cd2a81daac64470b1295851d29aba172a2d2d62 ++
      wordBlock 18 2 0xa918ec2f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible25Modes.m2380.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0xa744d267549d854833521c14c2b6ae82a460a9196a470a91d6a4f1a9476a6f1b09c2c470b1b29195946d6527624a0c9467451d314b4c5353191a9656a5999166e45aba2706b1c274729d1cdaca5b46a11aa9bcac0f4b0bd2c4ccb3331195a470a91c2d4a06d2d6451d254c2d646ad91ad66649aba3701d6911da74554c2a6ae86ac65498c92d62 ++
      wordBlock 18 8 0x508ad2275689d5c5abb1bd11a1b656b59b93⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible25Modes.m2380.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0xa4c7aa2f64b585c8aba9182a465a91d6a518ab182c2f0b1b2ac6f2465651b59499894274519d190a9652a5a872709d1ca74736b29119a54669711a7446a6f2ab46ac2744656d26764a56d467651d2590ab646b5a0766ae91c076706b5ca89a446ea0f6a846eac64b03d919584a5612c65519c99990681d5ca8ba447aa075b132126724b189ca8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible25Modes.m2380.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0x46879c4aba4c62c2f268689c3ac712b6c2f646d712360498d527614b5814748712a1c88ba5b5a9910a9462a519a9bc6c6cab332927624b5694b4c5353195a966645aba2706b1cdaca4466a0f2a9bcac2f4b1332cccc465691c2d498d9295b4b5914631518d94c2d66649ca89a446e9cd2a7356a0f6a846ec0f5b03dac4c9498c5474a6ae85ca8b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible25Modes.m2380.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 59 0x1c276b0bdac6f1b1bd94833521c19b946a1c1c270721ca9716a6442a260a9182a4f1a9476a6f1b0bc1195946d65276252d314d4c656a5999166e45c1ac736b2a6f2ab46ac0f4b0bd2c4ccb3331181b465691c2a470b526764a06d2d64519d94c2d646ad91ad6664da0766ae8dc1ada446e911da7455474a530a9aba1a847526724b58aac62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible25Modes.m2380.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 60 0xa89daa676ab18ec67646579236049d852d604b585474852d2d94a868695c8887222dc9aaa7442a119a9476ad1d465651b594a0c9427451d314b4c5353190a9652a5aba2709d1ca74a5c46a11aab46ac074b09d1181a470a91c2d499d92d64519d9474e530b591ab646b599936ae8dc1ad72a26911ba744aa073a81daac64518c9c073a84752632 ++
      wordBlock 18 3 0x19995689da9712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible25Modes.m2380.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0xb09cd999571236a276465791b5c49d854b4b709c1c873726a9ca88736aaa270a9182a465a91d6a4f1a9bc6ac60b11c2c6ca465651b5949d892d5a509d14b4c646a5aba2706b1c274729d296d1a7346a6f2b1332cccc46569195b499d9295b4b591467651d25474e66649a073681d9aba4706b6a076ab192c076470b12c656ae86c0734b589ca8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible25Modes.m2380.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 58 0x716ad9b9372a3a9712b0bd99b9468e81c488a5b5aa260a89c2a460a9196a470a93d6a51db09c2c470460651a194a0c94274519d194a96ae89c274736b296d1a7346c074470a91c2d498d9281b4b1914636530b591ab6664999936ae91ca89a446e911da744aa0f6a846eac64b03d926314b1954632530a9a075706aeac654a069ca8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible25Modes.m2380.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 57 0x1422cb1bdacccd4657a9716a64629d10a83c6a518ab182c2f0b1b2918194686526624a1c9427451d314b4c5353194a9681c9a8726a989c274729d296d1a7346a11aa9bcaad1ab09d1195b470b526764a56d467651d394c2d642b5a0766a98daa64701d9c0ad72a269cd5a83daac64b13351c2c498c54672701ce911ea83d6c073⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible25Modes.m2380.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0x9bc449aa12d2e16d6883d622f589bc6402b908ce4632930ae90d6a5b5aa4f1a93d6a6f1063442da2115304b4c852a61cd1888ca26328a86a2c1a908b296d1aa46ac074056b4195b06648199308bd8295b10bd844c9116b61a1b870aa1cd5888d222f68a86e2a1c90bda4ac9932b6911ba744aa073a83daac64b03d6c0f6b13261c2ca84764234 ++
      wordBlock 18 1 0x195e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible25Modes.m2380.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 60 0x6d7a951e0665610ad05b58454b12d2e101e840ba122e90aa246ca930ae9518a5c5a9918a9196a475a9462a918ab182c6cab332826f20a3c84b4c88bca26f290ab24c8ca846aa6f2056b418d20656c22f608e90295b10bda1a1b872b61cd2888d222f68a86e2a1ca744aa0f6a847ac075b03d8199010bc044c8116a21a1ca81d6ac65b01ce4234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible25Modes.m2380.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 60 0xaa46c139408e942b591152c49a812d2e10ae85b5a201d88bd640ab90aa24a88a435a96d6a6442a0f1a91c2a519a9bc6a918ab1801b59116b214a985b461ad18734642ac932329119b01d015ad0656c22f608e90295b10bd844cd1152445ad872b61cd588bda42f692b264cada7356a11bab192c0f5b03d815a80656023a092a2e1a1992a324cac ++
      wordBlock 18 6 0x91b3426f50a3d6a6f508d8c2b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible25Modes.m2380.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 59 0x2991e8abc846f6b1bdacccd05b5818d606d7022f584aba16d68807620f588bd64acaa7442a460aa462c6cab3328199106d6423a209bc828f2116b04b4c136b216d186b4626f292bd296d1a7346a6f2aa46aad1ab03d2c4cc0656822f608e9042f6115261cad8734a42f692b264cada83dac0f5b132418d0113221cd48a86642f0a447a4acc⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible25Modes.m2380.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0xb133818d6116ac48f012d2e16d6880d6403391bca4ac8932a24caba5c5a9918a7442a460a9476a918ab182ad1db03cac6cab3328195906d6423a209bca14a9872a622f28a86a9119a5c469d11a83c815ad0656c19920664c295b10bd84549116b61cd288bda2a1b92a26911ba4476a0f6a846ea11eb03d819580a56042f01152222f090bc24c2a ++
      wordBlock 18 5 0x2263590aae46f6a646e9d13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible25Modes.m2380.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0xaa46c195e1152c4b4b848ba12d48687a2af1902ae423392a224cab9332a9d10a93c6a518a9bc6a918b1b2ac6f2b3328155905e44199106d6426f20a3c84b4c85b461ad1872a622f289bca422c92bd29119a54669d11a83cacccc06568199208e90295b8686e223688bd22a1b8a8724236a446ea073a81dac07608d802958873524a8b056a4295a ++
      wordBlock 18 3 0x244abb21cc2b63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible25Modes.m2380.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1084 : BetaIrreducible25Modes.m1084.Ranked models[3]! BetaPrefixes.p331 132 136 :=
  (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3)))

theorem span2380 : BetaIrreducible25Modes.m2380.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible25Rows48
