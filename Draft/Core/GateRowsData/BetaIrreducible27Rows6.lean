module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible27Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible27Rows6

def input0 : Chunk := ⟨10,
      wordBlock 18 60 0x316a0c5ad318d8c73231e28ca0b32c2ccb4b45859165645b59185046161191046561195b470b11c2d471b11d54498d92670499d926f149dc5281b4a07528584a56d2c604b1912c654b5912da5518c9463651d25474a530ad4c2d536ab102ec42bb111bc447b115cc457b16d6c5c432035c827720b5c84772260c8a832330d00cf40abd05cf4270 ++
      wordBlock 18 33 0x12998531ab2274c8d8f2366c9bdb4073d03cb4276d1a3746c9252a095ad25c4097162686c9a1e26e70a635298d8a6f12a864aa1b2ac60ab192ac6caba12ae90c42b310b4c48831420c528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible27Modes.m823.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨14,
      wordBlock 18 60 0x39234e50039414e58539634e6ca39c28e78a3a86cea1c3ac6ceb4c3ae7138404e11939024f0b53c624f5853daa558c55636559d957715604d58405644d59435654d5c54575515d9459b29681a5a06d681d5a10168425a469695a5a56e32268ca0232c68cb9a3aa18eb863b618f0aa3c2d8f3aa3da2948ce528094a1252f494bda5cd1976526244 ++
      wordBlock 18 28 0x35304eb184e6093c255654568588cb8a3366949c252f09755263449a8326a882d0b8b4812d400b5a92d6b4bb612ee84bba22ee90d481358d8d6f135e44e40d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible27Modes.m823.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨15,
      wordBlock 18 60 0x5765166ca59d29681a5a06d681d5a10168425a469695a6c0b9b0ae6c6b5b8406e109b8466e201b8816e609ba666ea85bb616ee85d033741cdd074741d9d84076201d8817620dd91376649d9937a469e99a7aa25eb5c7ae32b02eac1bab0eead3a6b500ad406bce2af4aabdaab40ced074b43dad133b5102d501b540ee01db846ee444b9216e500 ++
      wordBlock 18 31 0x13c604f6b5571159c29b1a97a10de8457a161eb5b7ae6abcadaf696e05cb8176e4c8b933138404e4093c2d4f5853da24f6a95631558d956d155d4558135644d5943571515d54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible27Modes.m823.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨17,
      wordBlock 18 60 0x19614658d1a30869021a468695a1a56c69821a66a32268c91a32668ca0232868cb9a3ae18ed863c2a8f0b63ca98f2b63cea8f68a5233948d2523694912528094bd252f6973465cd49765262809a86e6a1c9aa326aca9ab326b5cac0bab06ead11ab481ad2a6b500af18abc64af3aabda2b41ced074b41dad133b5206dd94b8076e11bb9102e485 ++
      wordBlock 18 29 0x252b09aa22bc60af3a6dd10b8276e19db9036e4880c99832c60cb9834a90d6a435ad149d052f414d1053841530455411640c59131650c59531664c648d19334654c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible27Modes.m823.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨21,
      wordBlock 18 60 0x7664de01d78675e8407a109e9827a669ea897aa31eb4c7ae31eb9cac0bab06ead2a6b4c1ad3a6b501af18abc64af3aabdaab40ced076b43dad133b5102d444b7352dd94b8076e11ab846ee11db9112e485b9236e4cdb9402e505cc0bb30a9cc2b730aecca033300ccc0b3306ccd933366d44cf5173d4c0356b1d5b475751d8277611ad856f66ca ++
      wordBlock 18 23 0x2dd10b9322e4ccccd8b56f6d5c435716d9a21b8406e201b8816e999baa16ed85bba2740cdd074741d9d8407610dd88076205d883⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible27Modes.m823.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨22,
      wordBlock 18 60 0x1921464cd1953065851963468c21a408691a1a568695b1a66a32268c91a32668ca0232868cb1a3aa18eb863b618f0b63ca98f2b63ce28f3aa3daa948ce5236949d2528494bd25cd197652624498a026a1b9a8726acacc0bb30adcc2bb3246cc99b3286ccc035033d44cf5173d4a0356f1d5c475712d5d47601dd8477615cd8a03668dd9c2b674a ++
      wordBlock 18 25 0x58431a1025c139aa235636d5c5b57740c99832c60d30434e90d6a435ad149d052f614e1054c11550458d11640c59131650c59531664c6384⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible27Modes.m823.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨24,
      wordBlock 18 60 0x39034e48d39400e50539634e6ca39e28ea1b3a870eb1b3ad70eb8c3ae7138404e1093c2a4f0b53c624f1913d614f5893da24f6a95631558d95674559d958135610158435644d59435654d5d545765166ca5a06d681d5a101695a5a56f30a9cc2b730aecc91b3266cca033300ccd9b5133d49135274d4a035284d5b475711d5c4b609dd846f611d ++
      wordBlock 18 21 0x139425a1616958ccd8b52f6d4c1b56f6d9a20b42d2d0b8b4812d2a4b5012d6a4b5ad2ee84bba235204d503358d8d6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible27Modes.m823.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨0,
      wordBlock 18 60 0x316b4c70a31cc8ca0b32c2ccb8b46069195b471511c6c498d526764a56d2d64519d9474e530ad4c2d8687a1c2d88bd622f68aa662aa18b2962ce590bda4ac9932b49656299d8aa632a990c676472b5468951a394cad86c6e1d12874562b1b92c2c96d626d70a6f132d2d16d64b6961b5c8b6964b4b936a8aa19318c91c2c498c61c2c8a8664c2a ++
      wordBlock 18 17 0x95ab4a57a42f526d78c6894744926f54a4761d548a9924273936ac95ad25e489a1e26c6cc5ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible27Modes.m1552.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨1,
      wordBlock 18 60 0x51c2a2366298d8c52831620c5ad318d8c70a3282d18584656d281b4a56d2d6451d394c2b531aa1cd2888d222e088bda423390ac24a8892b224aca930ae4cea25958a6752a98d1cad4a2614ca886c7a1d128ac6094a825b589b5c31220c6f245b5917164634119904765129184b6961dac8898222708b696427092d2c9a1c316a14672872b222f0 ++
      wordBlock 18 6 0x31c21295e4a2762b1e253a12998⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible27Modes.m1552.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨3,
      wordBlock 18 60 0x31420c528316a4c70a31cc918504656926364a0752c60519c147498687a1c2d8734a1cec888da22e088bd222f68aa862c258b2962ce592a264ac992b2a4cad251a09656299d8aa60319d91cad4b295468951a394cad86c621b1e88cc24d2a25b589b5c29bc4ab592ad84c4c845b5918d0476512918536aa1b5c8765222608ad852631519c9474a ++
      wordBlock 18 10 0x4a279289d8b590952825e489b1e26e70ab992ae90c42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible27Modes.m1552.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨7,
      wordBlock 18 60 0x29cc4ab1b2ae90c5ad31cc91c5449dc5467651d254c6a86a7222f68aa8642b092a224cad933a89a5c299d4a676311a11cad49ac5289851a214cab86c7a23308ac6e4d2a252a096d62ad84c4c831520c6f232d2d16d645c591910466412da551bca1d9488982236088e822da5909c24b4b25c58ab19316a119584b1954672872b222f092a2e2b19 ++
      wordBlock 18 5 0x94e84a6622b6090dc09b9c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible27Modes.m1552.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨8,
      wordBlock 18 60 0x316a4c63646079195046569263549dc5281d4a56d2d60518d9474851dca1a1e870b61cec888d6223688a8222f488bd622f68b2962ce5908da42f692a224ac94b295468e532ae1d1088cc22b1b92c2c94a825b589b5c31220c4a831b28c6f232d2d16d6464411cd4476511dac4a46146ca536aa1b5c876522b61936a8a6312ac64aba1465612631 ++
      wordBlock 18 12 0x29bd9191b47648952825c40979226c6c9b9c298d4a7312ae90c42d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible27Modes.m1552.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨10,
      wordBlock 18 60 0x31420c528316acc5ad318d8c70a31cc8cb8b45d59181e46541195b471511c6c47551263549dc52c25519d9474951d3a1c2d888d222a088ac22a1b908da4a88930ae4c2d26970a6762a98d26b14a261468851a254cab86c6e1d108744a1d1588cc22b1b252a12da5536aa1b5c88d822b598b6964b4b936a89a1c2ac64c632465611c2c518ca4a8b ++
      wordBlock 18 17 0x22da3256ac979529cd51d508aa811cab90ccc9b5e312a64370256b4971025e489a1e298d4a731⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible27Modes.m1552.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨14,
      wordBlock 18 60 0x498d526764a06d295b4b0952c644b591474e530b591ab66649999368275a0b568675aa636aa65aaa1701adcb8ba71529c6ca7456a076a846ec076b04cec4c9b13351cad49ac52ca551a394cad643b998d6683d9aae1703d6915ba45729d54b05cec54b45b594daa64079c02b72d2e902ea42ba9c2ca8076ada5b00aecdaa518caa11d683d6915e ++
      wordBlock 18 5 0x1995e66d6dc173ab296c5ab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible27Modes.m1552.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨15,
      wordBlock 18 60 0x6807aa01ea86751d54498d9295b519c1474e646b19a9c68275c0ad706b5ca88a43ba9d10b14211898472b54688532a14cad643b998d6683d9c0f272b22915ba45729d54a857aad64b05cd16d645c591910466411dac4a4612da551bc9901e64479915e66441a918700adc03372d2e901ea52a29caca76b2ada5b00aec4a8519c9a075ab196c4c8 ++
      wordBlock 18 3 0x1aae64b58d46c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible27Modes.m1552.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨16,
      wordBlock 18 60 0x700d5c1734b0952d60530b59a9c706b6911ba71529cd5a8466c075b04cec4c9b1336c508b14a1468951a394cad643b998d6683d9c0f5703d9cac9a456ea159ab582ad61b05cec549b152d16d64644119184664126f14a4612da564079991066461a01d6a461aa19a407a902ea52a29d94ab696c0abb16a129584b19590ae702adca8ba83d51cac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible27Modes.m1552.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨17,
      wordBlock 18 60 0x66161999268275a0b56a981aba4701c9c0ad72a269468a73b29d10a744aa076a847aac60ab396c072b1326c4cdb1422c528b34a91cad4b295468951a394cad66359a0f1683d9c0f572b22915cab586c54945b591716463411910464611cd4476b146ca536a9901e640b9911e68075a9186ad66901ea40ba9d94a80d5474a642b9aba1a7352a0f5 ++
      wordBlock 18 7 0x1a01ea827526364b0952c60519c14749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible27Modes.m1552.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨18,
      wordBlock 18 60 0x4b58147496417990ab6664daaa16ae8dc1ad72e2e906ea53a29cd0a84d6ac60b04cec468472a1289851a214689532a14cab643b998d6683d9c0f272b22a159ab586c173b152d16d645c5918d04644129184b69546ca536a9911e66441995868075a03568475a918700adc03372d2ea01dab696c02bb06aec4884a5614632519c9c0aba447998d0 ++
      wordBlock 18 4 0x66d6ecc2d4656d1c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible27Modes.m1552.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨19,
      wordBlock 18 60 0x4607919504b59190ab646b199926a991aba4a41ba911ba734aa0f1a8466c076b03cac12bb04cec4c9b1422c528472a1289851a214689532a14cab66349cac9a456ea15eab582ad61b05cd19104765126f151b294daa64079902e64579991066461995866871ab19700adc03372d2e94a8a70b29d94a76b2c033b36a9295851d29aba1702ae9cd4 ++
      wordBlock 18 7 0x11d106644d9a1b6ad82901b459591756⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible27Modes.m1552.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨20,
      wordBlock 18 60 0x499d5281b4b0954749530b590ac642b598586a161aa606ae65c075702b5ca8872e2e911ba7456a135b01d6c12bb04cec468b13251cad51a214ca8532b598d2703c9cac972b2a915ca8566ad64b15251cd4476b126f14b6959b5c68075a03568475ab59700adc033a72b2a01da80d6ada5b00aec488b12a2cc2ab36a9463251d299990a7352a075 ++
      wordBlock 18 9 0x2c135b1435c133a8676c03546141195a470b52670⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible27Modes.m1552.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨21,
      wordBlock 18 60 0x51c291c544b581467651d2591ac68275a0b56a661aa646aa85aba0701d9c1ad72a2290eea73429d10b04aec13351a214689532a14cab643b998d6683d9c0f272b21cacaa456ea159ab586c173b1526c54b45b591716463411910466411d944a4612da56447999586ac6694a8a7652ada5b02ad19584a561a075702adca8ba447aa075472b198d0 ++
      wordBlock 18 2 0x6ab991d90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible27Modes.m1552.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨22,
      wordBlock 18 57 0x1a01eb30b5474851dc94c2d66649a09d6ae92911bab396c12bb04cec4c9b1336c508472b52ca551a25468e532b598d2683d9c0f672b26915ba8566ad60b05cec54b45b591910473511d94476b12918536a9901e66441995866d71a01d6a461aa196ad65cb4ba40ba90aea52a29daca8076cdaa498c529586ae85c0aba7351a0f5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible27Modes.m1552.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨23,
      wordBlock 18 60 0x4b591467651d254c2d531a9905e646b1985866649aa606ae65aba4701c9c076706b5cb8ba41ba94e8a73b2a076a84d6c072b01dac133b11a2c508643b998d2683d9c0f272b26915cab586c54945b591716464611cd44a4612da551b29991066d71a01d68475a9186ad65c02ba7652a01da80d6ada5b00cd463251d29aba1706ae911ea7352c4c8 ++
      wordBlock 18 8 0x536b6a19db00d5181b4a06d28584b0952c60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible27Modes.m1552.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨24,
      wordBlock 18 60 0x465411c54499d929594b191474951d394c2d642ad91ad6664999936a98daa646ae8dc076706b6906ea744a9d15b01dac133b1422c528472a126b14a2614688532a2915ba857aad61ab592c54b464412da5536a9902e645799910665619a1c68075a11d6a461ab61a407a902ea52a29c2ca8076ada5b00aec0abb06aec488b36a94632701cdca8b ++
      wordBlock 18 5 0x2a131534a99913705cd1756⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible27Modes.m1552.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨25,
      wordBlock 18 60 0x46141195e498d926704a06d295b518d9467651d254772642b5985866a719b9c68675a9986a991ab996ae91c0ad706b5ca88a41bac06bb13251cad4a2614688532a198d2683c5c0f272b25cacaa456e915ca857aad64b1526c54b473512da564079ab61700adc03372d2e902ea70b29cacab696c02bb1222c5a84b195474a681d69cd4a81d6915e ++
      wordBlock 18 4 0xb1635a0f445d59181e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible27Modes.m1552.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨26,
      wordBlock 18 60 0x498d926704a065281b4b095909e661419a9c68275a8986a661aa606a991aa99701d5c0ad72a21cb8ba446e9c54a744a9d15ab182ace5b01d6c133b1326c4cd462614689532a14cad643b998d6683c5a0f66ab85c0f545b591d9449bc52da5536a9901e68476901ea40ba90aea52a29caca76529dacb00aec5a8518c990aea81d6a11d472b1a0f5 ++
      wordBlock 18 9 0x2c50d4a46d46c951c29473251e2ac42b470b51c54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible27Modes.m1552.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨27,
      wordBlock 18 60 0x6a991aaa1702b5ca89a53a29c6ca7442a076a847aac60ab396c072b11a2c4c9b1336c508b14a2cd2a49ac52ca551a25468e532b598d6683c5a0f66ab85c0f572b21cac9a456e915ca7552a15eb05cec54b45b59171646441291851bc9901e64479915e66441a01d680d5a9186a865c02b700cdcb4ba80d6c02b470b14672642b9c073a83d598d0 ++
      wordBlock 18 8 0x664799b5b4b0952d6451d394c2d68275aa63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible27Modes.m1552.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨42,
      wordBlock 18 60 0x6648199308bd422f608d90236610bd844c911334454b116ac45ad88bd62a1b8aa662aa18ab862ca5908da4a8992b264c2d932b6906ea71529c6ca83c6a0f6a84d6ace5b01dac0f5b04cc142c050b8181a0606c22340a064281b110a61b1b8744a1d158ac6e4b0b934aa915ba857aad64b05ce1b5c8b696901ea42baada586872a11db01ce915e ++
      wordBlock 18 13 0x454e86a784235052b844ad8ae8e427692e2e4daba867418d60656c195e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible27Modes.m1552.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨43,
      wordBlock 18 60 0xa6604588116b61a1e86a721cd288ac222f68a86e42b0932b690eea71529cd2a83daa11eb01aecc6a050b8181b088d022360a06c423686c7a1d108744a915ba45729d54a857ac173052a01910089802918109c0448886d721d9488982227088e822c658b696427092d2e902ea56a29cacab696c02bb122018d00664042f0870b2a075b01ce915e ++
      wordBlock 18 5 0x236306260195b08d90295b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible27Modes.m1552.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span823 : BetaIrreducible27Modes.m823.Ranked models[3]! BetaPrefixes.p33 5 12 :=
  (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6))))

theorem span1552 : BetaIrreducible27Modes.m1552.Ranked models[3]! BetaPrefixes.p331 0 22 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11)))).append (((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))))).append ((((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28))))))


end Seven.GateBits.BetaIrreducible27Rows6
