module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible19Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible19Rows10

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0x15644681b8cc023a2994c025cf498a2262cc9ac6eb106b411ad511b73d2e045b840ee15bb952432460c99834a90d58452741520459031921468ca1a40a32468c99a3da28f6aa5244968ce5d949b0766c859b2366ccaac0bab481af40abdaab444edc44b7652e01db9216ecca0c8b85833190765b13971d26d02bb57054d118d323aa9ac11ad4d1 ++
      wordBlock 18 44 0xcd805590b952034400d2b435000e40052841a46232a88cd9a3dad9b336bcadaf6943862154463ba998c62b085ac21ae14b0d6a435ad14bd859931a56e528094bd26a1b9a872b440af18ad076b43dad440b7352e11d94e525b9498d72e08d0d0b45234⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible19Modes.m1594.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0xb73d2e105b856ee549cc6b76103d8a23675a6c0b9b0666e409b9aa6ed85d0337640dda8176e51e08d7a469ea447ad32b02ead2a6bd02af68ad033b5206dc44b7652e01db9216ec44bb32b302ecc91b3681cdc0b3761d444f5244d49d356d1d8077624476b45daf17a32ab561bb532ed5ccde8b53946c119b9a26eaa6b046b440edc74d440f671a ++
      wordBlock 18 27 0x1eb5bb51c36318cde87661a7610dea8cb93373366d4a035284d8c01d113760cddb13b8236e41dbb2373066cc8bb36666e181b862743dab106b5442d511⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible19Modes.m1594.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0x8e8a65300973d26300cc21731adcce935083d5e4762880c99834810d2a435610e4085244149d053941520454f11640c591319214648d1a328691a8c91a3b618f68a3daa949125a8196b465af19ad326c1d9b32b302ecc91b3681cdc0b3761d5b4756f1d8077608d0c8b85833190765b13971d26d029b46b3046cde8b37aad4e50634c8eaa7671a ++
      wordBlock 18 31 0x54d00d2a23c629b33756f6d8c6038600e188628cd411b60450d6b452f61a56e3cad94bda6a1ccc2b75300d856e5a4496e526a449b1133066cd998342d0e58855911a06e3306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible19Modes.m1594.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x4e18138624e20139624f2b55883570d16880cc2173106cc6b733a4d840f6288d8a33675a2d8b8b7022de88b7aa368ccdb0336c4cdb9439074e6ca3ad31362e4d91937614e4093da255b4559035644d5d945a4096c1d5b1116d4ccdc0b3761d40cf5113d49135274d5b47608dd8d70b66635344da44369d0ea444daa56c85d4e50e71ad8217634c ++
      wordBlock 18 39 0xe518561c0b4604e2a15cf2d8b30eb1b4f0b55636559d9681b5a109695bcc2bb3280ccc033366d4a035711d846f615bd9d28b5612da053d025a3296cca5b40b3066cc8bb36662e8a4d44035440d51135644d67639100e61a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible19Modes.m1594.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x883364ad1266489d9248d912b649132646c928694c43131c08cb9345d99182a47112221c8aa062ccd240b8aba3300ccc429318c5102e460691c2a48075402b51d3a128687356201d888d22a1c900cc95954a58e42ce258b8a419290c4a51d29694ca33458b92c1d520c948735252e122c84aba12d68b0764a33318c91c2c8a864cbab45d7a2cf5 ++
      wordBlock 18 7 0x9da24ad3246d125e88c193445992d4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible19Modes.m2566.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 55 0xc99089322221e240b899902a870aba4300cd102e489814073509c1484252d2e1cd288bda2a1b8a8722cad900ce44a89132246ca932b4a9a031641186049d7a14d088b20962e26e50a51829694ca33458b92870521c9494b8487212a884ab212d6928cc95a8316a11c2c4b1961a1c90bc0959025c78ca2b4a18242c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible19Modes.m2566.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x4ad722acc912b6241d8b334902e2540099102ae90c792440b9195a46d71201d489812840509c1463151d2612868734a201d913224ac9932b4c5104618214d0873d222c892aa49518258b89b94290d4a518296851d5c49d8528704b07548705252a121e84aba12d486b522c1d933289716298c4aba1519c9474a88bc0951025c792860531ca42c8 ++
      wordBlock 18 3 0x9daa31e44c910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible19Modes.m2566.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x3264113604718a24c88aa3099a848d6244f026640a9182ae90c71232c6d1676471912360509c14749852a21cd288a0222f68aa262cad9132246ca932b64cd231641196088b209b9429460a51949d854870521c9494b84aa212ac84b5895a825c58ab19316a119584a5612c65519ca22f090bc24a8b25640971e26eb127594a5812c7590b224aab ++
      wordBlock 18 1 0xc711⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible19Modes.m2566.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 59 0xc113276a8c9134758a2acc8b3364af1240b8950026440aba4318c5102e46d71201d48d812d64518c54749530b616d68734a201d88bd240ab912224cad31441196050d214c3588a209518258b89b94290c4a51829684a7a1458b9276152529494b8487a12a886b522c1d90aa24cca2ac65295887350951025879161e4a5812c3590a224aab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible19Modes.m2566.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 56 0x276892b4c2764a248845919176688870902e25e48a918300ccc500440b91c2a480752d6451d25474e852a21c2a88076223688a022a1c900ce448831441196050d222288258b8a43529474a5a5328cd2761520ad487352521494b848ba12a88b07642a8928cc9a1c2ac651c2c92a2c951025878cbab45d7929608b0d64288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible19Modes.m2566.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0x4ad71a48d71226a264a89d1122e45d99182a5052d906664ab999aa68235c19372e4e9066a4b5aa0cdab336c113b13c6c4f54656d463151d394b4b6664999936a9929c64a744aa505a9bc6ac64b03dac4c9b34491a2c528ad9bab68216ccf5458b92c1d520c9494b68695c873726a9c9ab729ce90d6a9476ad1d470b190ae701cd175e4b0d5cbab ++
      wordBlock 18 3 0x1235c4b5312364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible19Modes.m2566.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 55 0x1a288a9c79122e4b57193a8682369066a4c5aa318509c14b4b656a1a1ad6a98dc488726429c64a744aa260a9322a91846181275e528ad959066681c288a5c7aa045b010d162e520ad4872521cd494b66e51a1a56a1c1c873729ce9116a9196a475a9462c4f0b33292c65701ce911eb1321175e4a1812c756a6829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible19Modes.m2566.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 54 0x44d829260448b9a08d6a2229460a8c62c113518c595a8709c1c990a5b5aa11ba8982a4cdb09c2c4c950d214c7564219959066681c288a8116a719b040eccf5458b927614b07548705252d99a866e51a1a56a1c1c8aba435a9518a9196a4f1a946129584b19590ae72a2d161e4a5812c7566eb1a9a072aae9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible19Modes.m2566.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0x48d712b5c71225122e45999a08d711c29066a4c5a9460a8c62c4f5b2321201d489814270518c54749666499dac68981aba472a269d12a9336a6f1aa462c0f546181908666181a08572ea69106a5c7a9cf4b0b22c510458b92c1d521c14d4a66e51c870726aa9116a5462a51851d2990ae6ae86c4c84587927594a1812c35531c99bac6a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible19Modes.m2566.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0x69222926668a21166664aa1a8887064dc470a419a9d1d470a94270646ad94a8666499993686b5a2606aa25ada57264e90f6a744aa11ba8bc2a4c8a9415196050d219046661819bab70a22971ea9c66c2c8b144127614b075462a521c198a86a1c1c08b726ae9116a5462a4f0a9476ad1db3329467272a2ea11db132129604b0d54c726a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible19Modes.m2566.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0x448b9176648d612d5c529cd906664aa193ac6a2229066a4c42a318440b923604b59194a86a201aa896ae91c076712a29076a71929cd2a81daa11ba9326ac64b1326c500465811c7450d214a2b64119a86370a229046a9c66c103b1441162e47571482b521cd4d4a721cdc888729cea4f1a946119586ae85c07345d79296066eb1caaba5442ccf2 ++
      wordBlock 18 3 0x1227669221a288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible19Modes.m2566.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0xa5c49a288458a9182a528cd939064ea1a08d6a221c193711c2c113509c147496ae91c27071222911ba51029c64a744aa11ba8982a270a9326a505b01d6c270b1326c6f2b3449186065641c288b040d1d5c49d8528704b075482b520cd494a666a19b946a1c1c888a8196a475a93c6a51dab4752c65518c9a075706ad28604b1d54c3266eb1cbab ++
      wordBlock 18 3 0x112604758a9260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible19Modes.m2566.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 58 0x6aa32926648d61906664ea1a08d6a221c470a419a9316a5182a318b044d4270686b5aa89709c1c990a5c5a9c64a744aa260a9321196050d21904665641c288a441a971eb040ec510521c1494b666a1a1a56a1c1c08b721c9c8aba445a9518a91d6a5184b195467266641c0ab72a2ec4c849d6529604b1d54c7266eb1a9a072aae9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible19Modes.m2566.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 56 0x716451d62b1bc599a268a21122e64ab9a08d6a2229310a8c62c113b13d52360518c54b4b652a198806ae91c0aea5b5a9cd2a846ea4cdb03d6c4c9b1bc9196050d214c3564219a08570a229cf4a9c66c510458b927614b0759b947022dc888722aea4f1a9462ccca465612958642b9aba172a2d161e4b0d59bac72aae9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible19Modes.m2566.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0x4ad729266458a91666528cd90667064dc470a419ac113b23211c2a509c14749646b599926664d9dac68981a2706b695c2707210290f6a744aa4c8a9416a918b0bc1175a461819046661829106a5c7aa105b0b211d5c49d85462a521c1494a68695a870726ae9116a5462a4f0a9462ad1db3329c1aba8476c4c849d652860531c99bac6a1829510 ++
      wordBlock 18 2 0x71645235c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible19Modes.m2566.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 54 0x69221a288448b91766529cd906664aa1a88870aa29066a4c42a318440b92d64652a1999366991a8806a991c488712a1c993a744aa073a81daa501b3449196050d214a2b66eadc08370a229046a9c66c510458b927614b075487352521c08b721cdca73a94751958701cea11d45d7929604b0d54c3272eae9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible19Modes.m2566.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 59 0x12b5c69235aa8ca8999a288448b9939064ea1a08d6a2229066a5181102e4656d427051d254b4b656a1a1ad6ae91c1ad71221c5a8726429cd2a81cea260a89c2c4c9461811a2c528ad4c756411999a06aea5c288a411aa045b010d162e520ad4870525299b946a1c1c87372221c9aa729cea065b11c12c65701cd175e49d65286066eb2ac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible19Modes.m2566.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 60 0xb1b25a288448b9182a68235a8887064e92d6a5182c113509c14631656a1c27071221c99372a26911ba44769d12a7456a11ba8982a4cdb03dac270b1326c4cd46181959066681c288a54569c74a8416ccf5458b92c1d520ad99a866e51a1a56a1c1c8707222290d6a9196a4f1a9476ad1d498c52c65642b9c1ab4587926194a1819bac6a681cbab ++
      wordBlock 18 1 0x29260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible19Modes.m2566.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0x48d712b5c71226c6c9448b9176664ab9a08da419a9316a8c612260509c14b4b66101a2606a991aa89702b9c27072109ca89a64629c64a73569d12a847aa260a9336a918b03dac4cd468b14a2b6421998606aaa6971eb0b22c510458b92c1d520ad494b6a1c1c873729ce9116a5462a4f5b13c12631701ce911eb01cd26194a1812c356a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible19Modes.m2566.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0x8b3369066a8336accdb044ec4f1b21cc16d606648236408d9824cd096b4295b1132445ad1264c4b4b842ba16d6870aa201d88bda2a1c900ce42f6918ca911da5b5a9d12a846ea4c9a9336ac64b03dac4cd05654175e0a68c434e12eae161ea411aa105b040eccf504b5a121c848b212ae84b5a1c1c8b0764a33a94762a19a83d6c0738b3d64a2b ++
      wordBlock 18 12 0x768a20cd92b4696660ad9246c9b1bc6c913066a8235c113c6221c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible19Modes.m2566.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 57 0x29066a518024c8840ba16d68a86e2a1c8b2b6403391bca9d12a9322a918b344819a008b20459088b22971ea8116c043b1440139404eb019a8093c025a510ea048f0123c8494b126a2121e84aa212d6870724a339332a9116a5462a475a9462c4f0b332815a808bc023a011322911eab196c0730a68042c886ab242c8928aeac75⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible19Modes.m2566.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 52 0xa618216ae92bc6a0cdb21c0499012d2e10ae85b5a4cada7356c0f6066801bac09d64459088a222619933d6a860b040ec510b33d4139004ea019a808d6024f109560255909696121e84aba12d68b07642a8a435a9518a8196a51806560199008e8045488a8664a8ba83d415900a68043488b3d64288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible19Modes.m2566.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0xae9019aa85aba2ccd92bc69066a43569460a8336c8f0b346823a41234210ae8807646f2a5c5a9d12a8982a4cdaa462c0f5b1b2ac6f2b34481bac09d66161e88b22261992aa6c51004b5813ac093d425a10a3c044f0123c0494a8487a12ae84b521ad48b0769518a9182a4f5a9462ccca0634022f0113221cd4a447814d010b2242c8933caacf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible19Modes.m2566.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 52 0xa419a9460b23c0499312d2e1c2a900ce9d12a7456a505b3448196012eae1aab88b22971ea8416a719aa182c103b144012d604d60155808d6024f00956025590969428f0113c048f21252c49aa84aa212d084b5a2c1d90aa24a33a445aad1d08d804548a847414d00a58043488b0d642c892aae4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible19Modes.m2566.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0x4d9826f1136aa102e852a21cd28a8724033912a29910a734aa076aa462ac64b1400175e065801bac08d20275988a222aa9a411aa719ab3d2c103b1440135e04e50155808d6024f10956025590958025a11252c49aa84872122e84b521ad48abc642a8928ce9518a93c6a518a946419580a5604548870b2c07310d221a2c90a224cf2a5442ccf2 ++
      wordBlock 18 8 0x5e4846f18ab3044f1858ba9066a444ec873⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible19Modes.m2566.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1594 : BetaIrreducible19Modes.m1594.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span2566 : BetaIrreducible19Modes.m2566.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible19Rows10
