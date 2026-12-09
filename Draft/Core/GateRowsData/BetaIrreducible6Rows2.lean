module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows2

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xd32435490d6b438d20e4083b610f688524414bd854811552459031644c595b1765063a41932465ad19b2869021a64a32368c99a32808cbda34818d2a63a898ed863cad94a0252f695b465a1b96a265d9498076624498a1666ca9aa266aca9b2b66cd2ac0bab076ac3dab440ad11ab4a9ae40abc64af34ad033b41d2d11bb5102d481b846eec64 ++
      wordBlock 18 60 0xf69452461540058d6164405ac916d705ba41940069001a46c6aca1ad2c6ba41b6aa30ad8ca1633648d8da36f18dbda3ace8f69650f1943da5b5b96d7263649aa226b4b9b6aab485adbdab846ae34abc2daf182bda5b406ed0f2b491ad446b5b5ad840b6346e02db82b6e1adb90b6e503ba102e8d2bb0b6ed95bb6b432660cbd833a20ce903481 ++
      wordBlock 18 7 0x5b1b9456eb035b606ed8d6b80ac3ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m3243.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0x6d205b8816e649bb616ee89bda2740cdd074741d9d84076201d91376649da8977651e01d786b5e24479215e48d7a101ea89ac0bab0f6ac99ab440ad326b500ae40abd12b41dad0f6b446ed244b49d2d4c9b5402d6d1b7652e01db846ae48db9b2aec64cc0bb30a9cc99b3280ccd933b61d456f5280d4c0f5481d82b7615bd8c0b6364d9b2b6b4c ++
      wordBlock 18 50 0x6e215bda576119d95b76d6deb4b7b691eda57b6a9edac7b6b6b485adb5ab6f1adbdab712af696d246b4c0ed446b5b5ad712b940ee5adb9c4ae903bb0b6edaacc0db3285ccbdb3636ce2075246d5b5b574cd656f5b49d6d2f5b5bd6d73602dd8c0f6688da2176903dad276b4b6c1d9b1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m3243.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0xd20434c90d6b438d20e4083b610f6883daa14bd8554915b4458d11640c599217650654c196b468d21ad32302e8c8da32808d20634a98ea263b618f34a3da2940ce524495b465a1b97652601d98912628599b2a6a1b9aa266ac99b2b66cd2cc0bb30adccc0b3364cdc4b3749ce40b511bd4a035303d5a275913d82b76302d8d9366cad9d33691a ++
      wordBlock 18 60 0x980ac36f10f69453031540c58d616d705cd118c086aca1ad2c6d941b6886da51b6aa30368ca1633a28ce9236368dbda3da59406e53a495b5a5b5b96d725ba49759260ad98e926da59b6ab3036cc1db3236cca173485cd8db5076d491b5480d540f5636d59d356d6d5c43574cd6d93602dd8c0f654cd9a236885da4036903dad2c32660cbd833a2 ++
      wordBlock 18 3 0x3581ecc8d6501e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m3243.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x35e48d7943644cda1b36c6cdba437650e48d39b28e7923a408eb1a3ad30eba44c0b932464c99936764dd2538404e4093c644f5853da2540cd5244549d15636559d1567655d25581b5610159135656d5d945891166ca5a06d69025a56d6c64cc0bb3266cca033481cdc4b3b61d40cf511bd49135481d5a2756d1d5c4b60add846b6485d9b2b6749 ++
      wordBlock 18 58 0x4ce975446d940cb4852dbc4bda52f6b4da8936d70e50339a34e9003ad2ced943b654eda53b6a8edac3b6b539924e999527056119599259e4969595b6556dadcc0db3076cca1732f6cd2173676d41d35246d540f5674d59db56d6d5c435b5cd8c0f6488d9a236885da40f6b4b2d204b4a92d8d8b7922e408bb612ee88bba435204d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m3243.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x46409190388912224626648c4a9464692364889d22b6491324a4853240d12465240e12448491a24852407895ad25b58a81d2a86cab1b316b5101e4656d2035508cd4636519da142e872b6203588bda402b92d2c9ace2a654cb634a6552d9550d8e14ce9358cca1b458da2c2d250b89a1e298d526354a0754c2b8687a4233930aca7955358e1ace ++
      wordBlock 18 2 0x31204c485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m3486.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x29214a48d312011900524014d108491a1c6087192224090900aa1e2ae90c488312a0c5ad488d526364a07946f252d2d4c2d889822270912224c2d252209ace32d8d29104b6554363852222d95909824b6325400963629400a5ad31400c710458d9184052102123684a02228088a162ca8256b09a1e4607926708687a42f2932a0a710531821ace⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m3486.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x52441491a849c21c6488902248d90900981e2ad84aba4316b4c688464612d64518d547498407a1cd2876b2203588982227088bda2d6191bca4ac9932a494ce25a2096ce26d30a91049e552910509814d615368a14ce85b3a1b4c909809ba4290b4a5ad31c411674459d9184046119284088a02428093348942e25c41181e498d4a79532e8a2cd1 ++
      wordBlock 18 11 0xc880312a4ca8992d84a48529234a4a932400c992464014900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m3486.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0x8491a1c60871922240893264240260789a1b2ad84c4a832a2119104744122354b5914b4b530b616d6889c22a608b1822da5910ac954c25b389a884a4412d9552d8e148885b3a2d95929824b6329400a5ad31400c50331c40cb18459c11840461191c6052101495b848da128088a022a888b2a095ac4607926704a56642f2932a0a710531821a88 ++
      wordBlock 18 8 0x29214aa882aa24c4803264919005240d4913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible6Modes.m3486.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0x5240d4913890b624858923624c99120097922686caba432a2119104646120354b5914635518d9474952d2e101e8734a1d94876b2201d8a9822b59910ae4ac9936a894ce25b389a882a44116ce49e552910535854da28522214ce86b2a4a6092d8c950026e90a500296b4c50031c48cb1b459d1184047191495b93348942e310ad26354a564a795 ++
      wordBlock 18 10 0x85102244091102142d25200a4852aa20c4803244d1900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible6Modes.m3486.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x46401290052409490352449491a8491212468499a248089324942b280d4aa1b2ae90ada5306a8ca884407919184656d2d634b69540338734a201d88bda2a60900ac9a8826b38a9952b65528d14a44129954b6554363852224b639358c950026e90a50031400cb1846101484084bda2a888b0b62cad26878c42b530ae1a1e908ce4c2b5358e1ace ++
      wordBlock 18 6 0x891012236889d244c990998c480⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible6Modes.m3486.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0x7244dcb5ba9216a4adb0c0ec44644079102e460751a1e470b52da5508cd4749642b591aa666499995668799b5c68075a0746a991aa66702a5cb4ba40ba911aa446ea01da81d2a076a846ec02bb01dac0f1b06aacc2b45b391b4c49b4529954b655ca6672d8ead13ab6559074669999ba46a2169076a511acd13498d5281d530ad4d636a65694ce ++
      wordBlock 18 12 0xb120546f1b12a6c4ad5299a948d4491916355286d924665119c903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible6Modes.m3486.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0x72d6ec303b1c491a1e47441423351b294c2d66879a07668e95aa66712a1cb4ba81daa270b00aec4a8b1bc916ce4b441426050d8da9106b655c3a272d8e9488a5b3aa710ab6551670461191c604a1012c2d52101907466119988066999a8406a201c84072201c992a41d29444a54029c60a9102a500b046ec440b1402cd10499c2ac6053182ad10 ++
      wordBlock 18 4 0x6ad3126d664919a5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible6Modes.m3486.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0x45b591c2d518d54c2d646b595ac6ad65ab61702a5c1ad72d2e902ea52a29918a81dac42bb12a116ce49b45279552d8dad9572d8e9488ab6551636461011c604719128404b0b5481b52101907666101988066981a0a96a101a8806a205aa8872101c880a41da90f6a51129500a7192a440a9402c500b344126354a566ac60531819a887298294ce ++
      wordBlock 18 8 0x6953146c964901a5ad72d6ea485a9236a4a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible6Modes.m3486.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0xb0c02c710b1c4916d645c41281e4ad65463551b294749536a9981e664619b5c68075ab59702a5c0ad72a269918a744a9daca80d6a076a99c2ac64b03c6c670b1b2acdaa45b3927954a4412cd1535859b4c6a441cda2a9c42c260458d91674461191c644a1014840641d99840662019a646a101a88072101c992a5119181e498d5467072e8a94ce ++
      wordBlock 18 16 0x53345ab4c51b25c4a9716b6c68872d869688649199ba26ad269266a59d2a300a9216a48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible6Modes.m3486.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 60 0x66d6d26d672d6ea4a9b1c4916d645c411c2d499d946f2646a991ad6ad65c02ba446e9918a744ea270ab696c4a8b30ad16ce49c41426052981c3a272d8e9488a5b3aa710aa44118464a1012c2d5206d484066101988066981a8816a215aa8972101c992a5402a440a9326a500b046ac11bb1102c503b344d181e499c14c2b6a9814d6366a21a995⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible6Modes.m3486.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0x668799b5c6a999ab59700adc076712a1cb4ba407a911ba46b294a8a6462a074a81daa11bb00aec42bb12a2c6ca4a4412cd150d8d4a6052d8d4d6166d31cda2a5222a6d1aa442cda2459d1184047191481b521019074661019880669999ba46a101a8806a205aa886aa25c840722029074a5402a440a9402c11bb140eccd24a5652d6145d31ca60 ++
      wordBlock 18 16 0x6ad3146c946b392d94ab6511a6664919cb5ba4999191846879267449bc546ca51bc94b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible6Modes.m3486.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 60 0xa92b6c712b240d1c2d474412674509c14749646a9999266d719ca8676519dac680d5a2706ad65ab616ae91c02b712a1ca89a446a911ba56b29cd2a80d6a11ba89c2ada5b1222c4a8b30ad29954b3452d10509819488a5222a6d1459d11c60471912749669919ba46a2169444a5402a440a9402c440b1401281d4b1814c2b531814d636a655cba2 ++
      wordBlock 18 11 0x11cd2a76a916ca72d851240651019ba271101c95ba9216a48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible6Modes.m3486.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0xab2b6c710b1c4916d6499d946ca530b5c4a872d2e9daca99c2a918b1222c4a8b1bcacca845b3929104b655426052d8dad9570e89cb63a522296ceab6551670461011c604b0b5481b521019846662019a606a101a8806a205aa886aa25c84072201c992a51029444a71829c64a9102a500b1402c503b3441181e499c1aa60a7442ac60531819a88 ++
      wordBlock 18 8 0x695314ac949b599246696b5cb5ba9236a4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible6Modes.m3486.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0x66d71ab596ad85c0a9712a1cb4ba52a29918a80d6a076aa462c42bb12a116ce49e5529104b3454a6052d8d4d6166d31cda2a5222a6d1aa4411636459d11840471911d645206d4840641d99840662019a6066991a0a9686b5a8406a201aa886aa25c8407220290f6a511a9500a7192a440a9326a500b140ecd12498d5295966a21ca6072e8a94ce ++
      wordBlock 18 14 0x6ad311d92476a946c9ab651cb5ba9236a4a9b1c4accd145b59191851b2946f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible6Modes.m3486.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0x45c412d6451b294749646a9981e664619b5c68075ab616ae91c02b700cdca89a446a911ba744a9d13a76b2a270a99c2a6f1ab696c270b19c2cc2b45b3927104a4412cd14b6559b4c7098296cea9c42ad95459d11840471911d6449d2528404b0b5481b52101984666991a0ad6a215c84072201c992b046acd13460792670519c14c2b5358da995 ++
      wordBlock 18 15 0x2a676b1a21cb61a5a2126c964a019ba27256e9266a4c029674a82b6c710b1c4916d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible6Modes.m3486.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 60 0x460751918468791c2d4a9814b4b646a99a1e66d71ab59700ce911aa446e91aca52a29d13a81d2a076a846ec42bb1222c4a84a34529104a6552d9550d8d4a60a5222ad954610128404b0b5481b521019076661019880669999ba4682b5a8406a215aa886aa25c84072201c992a41da9500a9102a500b046ac500b140ecd13530ad91ac6a655ca60 ++
      wordBlock 18 7 0x12ac9528792a1e46b394cd272d6e9266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible6Modes.m3486.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0x440b91a1e470b51d10488d52674500ad427051b2946f252d2d901e66d719ca8689c1aa666ae91c033712a1ca8972d2dcca8a407a902ea446e94a8a734aa074a81daa11bb00aec033b12a2cdaa4b3452d1050981436352d8d4da265221ad9572d8e9488471812c2d66999aa89a41d29444a54029c60a9102a500b046ec5004b1814c6072e8aad10 ++
      wordBlock 18 13 0x1ab4c51b251ace44919924665101a24069101a4856ad25c44072d6ec712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible6Modes.m3486.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 60 0x69101a5ad71101c95ba9236a4adb240d16d6470b51d10489c1463551d2591aa646b595ac672a1a159689c1a81d700cdc0a9712a2902ea446a911ba734a9daca81dac1aab12a116ce49b4529954b4414260652229488471811d645206d90766a215c992a41da9444a9102a500b046ac500b344d26354b1814c2b706a94c606a65694ceab442cc60 ++
      wordBlock 18 6 0x69525954c449011260649019446⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible6Modes.m3486.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0xb1c42c712b244116d646879281e500ad46ca51bc94b4b66d71a01d702a5c0ad72d2e911ba6462a01da81d2a076a89c2c033b09c2c4c9b133ac670b1bc916ce49b4527104a441436366d31a91070981c3a272d8ea710aa442c260459c118464a1019074641d99840662019a66686b5a8406a201c84072201c992a41da9446460792635519c294ce ++
      wordBlock 18 12 0x51b45ab4c51b26c688a5a211a6464919a5ad72d6ea300a9216c303⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible6Modes.m3486.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0xa21449031244e20ada499aa485a9236c01bb0c0ec903056b4199208d90295b0b69444c91133845ad840ba1cd2880762035883c62da5900ae40f292b3a4b4b932b6901ea40ba911aa46b29cd2a744aa01da81d2a076a846ec02bb03c416ce0b6544b638b6564b63ab44c25ad84bda9074a511acd138687a4233930aec0f205338299510d8e1ace ++
      wordBlock 18 7 0x22b4c0ae922b5b8ad722b640a44c1246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible6Modes.m3486.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 60 0x124004910124621b64889022688aa102c01b064602270116b44b4b86d7222f68a87a402b91bca4cada40ba98d6a72a2a074a83daa670b00aec033b12a2c670b1bcacca805b381ace0a358291012d8e14888b6564b63a5b3aad9504d9025ad84a0212f688a1642809286e9440a51129c60a7192a440056b018d608e961a1e932a29d1086b3acc60 ++
      wordBlock 18 4 0x8ad30254c0a2002900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible6Modes.m3486.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 60 0x92d6e9840b210016d60646044c91133845ad85b5a201d8ad66423592b264b4b932b6901ea40ba96d6a72a2a01da80d6c0f6b10aec4a8b32a016ce09e5429100b654426010e944b6385b3a26d18b6564a6092d8ea8d104d9025ad84a0222808aa222a898b2a24280a511a9c60a7192a440a9326c503b34422235ab18014ce0a3461a88ab442cc60 ++
      wordBlock 18 5 0x28800a40049031244e20ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible6Modes.m3486.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0x124004910882b64cd1a499a9840a9216c710b2102c910b33441918113244549116b6101e86d72201d898d62b5991bca4ca9936aa901ea5b5a9918a734a9d12a8076a035a89c2a918ab192c4c9b19c2c6f205d301b4c09e5428d60a440426085a221aca90982a910b098025ad1264a128088a022a8990a029446a7192ccd20635842f20533aacd1 ++
      wordBlock 18 7 0x22b4c902b64b610923428800a4004880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible6Modes.m3486.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0x1244c491a8698220ada499a9846aa102ac2db006ec903064601995089c02918113261cd28a9822b598b696402b92d2e911ba5b5a9918a744ea01da80d6a270aa462c033b12a2cc2bb36a814880552c2d951098216ce90e8a4a6092d8e4d63a5222a91009324495b1264a128084bda22808aa222a898b2b64280a5102c440b344c18d60a6561a88 ++
      wordBlock 18 7 0x191ba607a9c2d0640028850a4004903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible6Modes.m3486.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span3243 : BetaIrreducible6Modes.m3243.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span3486 : BetaIrreducible6Modes.m3486.Ranked models[3]! BetaPrefixes.p331 0 25 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28))))))


end Seven.GateBits.BetaIrreducible6Rows2
