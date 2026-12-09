module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows10

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xaf586d046b5442d513b840ee15bb8572e5490c91834810d2a439020e6a8527414e5054811644c635c1923468ca1a408691a8c91a32668ea063b618f68a3daa949125274968ce5a8196b465af1976526b4c9ad726c1d9b2166ccaac0bab066ad206b4a9af68ad033b444edd94b8076e48d0c8b8583396c0eed4cbb570634cac11ad103b5346dc74 ++
      wordBlock 18 41 0x52461940069031a52e3dadac6aabdadb51c038600e19854338eeaa5313b852c33a21a56e3ca994a0252f69a86e6acab41dad0f696e525c449a910342d0d0b83961148d8681b8cc0a3a2e9744a5d1398a2262ca98c0263029ac6a6b1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m1596.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0xd5e4b6103d8a37675c6c199b9026e6a9ba81740cdd9037644dda44769d1da8176e51e01d78235e91a7a911eb4cac0bab066ad206b4a9af68abdaab40ced113b53c6dc44b9216e48dbb112eccabb40aed1acc91b3266cdc0b3761d444f5274d5a0756d1d5bc7601dd8235d1037a32ab561d4e51b0466e689baa978216d4d1b71d35103d8d33671a ++
      wordBlock 18 30 0x7a202b446b5102d444cca035303d8a176300d8c09d113760cdda3376c4ee08db9076ec1dbb2373066cc8bb362ecd999b8606e199bbaa76346d513b840ee54ccc21733a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m1596.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0xcc6b75081d5e536103d8a37675c0c91832660d20435610e6a8524414e5054f11640c591318d7064851923468ca1a40a322e8c91a32668ed863da294912527496a065ad196bc66b4c9b0766ccacda075033d49135274d5a0756d1d8077608d0c8b85833190765b0396c4e5c7498d326d1acc11b37a2cdeab539415344634c8eaa75103d8217671a ++
      wordBlock 18 24 0xe19a3baa1a56f615cd8c0a6a449b1133066cd91b36660d0b43961148d8559418b28681b8e8ba5c33973c65d1398c026b1bcc21731aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m1596.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x5a2016885cc21731aacc6b733a2d42075794d840f628d2d2a4b7022dea8da3336c0cdb1336e50e41d39234e6ca39c08eb5c4d8b939024f6893daa55b4558335640d5913571115d945a4696c1d5b5316d5ccc0bb3246cdaa73761d40cf5113d491356f1d8237635c2d918b6662eaa4d4d13691136814e6896c8dcc11b539439c695c74d8d33671a ++
      wordBlock 18 28 0x5a101695bcca035300d846f615bd8a1763002d58568ca5b3296d1acc19b322e2e8b8ba662eea8d44035110d5133565138604e20539614f2b55880570cd668d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m1596.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 56 0x26648c9134499923648923644c92ae90c033440b9201d519d9474985b5a1cad8734a201d880d62a1e900cc959525874a9a5328b9161d4a58d434b8535a2c3390b3a4a2e26e50a41d29694a7a5328cd162e49d852835520cd494b5352e121e848ba12d686b5a2c1d908ae4cca250b89a1e4a0754c2b908cc9a2e298754c33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m2568.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 49 0x1221d89074aba4300cd1c60489814b4b88a02402b91222468891b28c51046199286650d2e228d928ba4c3525460a41d290d4a51829694ca33458b91d5c49981487084aa212d686b5a2c1d25c409a1e499c14670872a22235908ce4ca8254409a2e29c60ca2b4a1812c35531c24288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m2568.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 53 0xc910913251666535264af126440a9182ae90c710480752260509c148408734a201d92b264ca926ea918604b1d214d688a222aa9933c4962e29074a43529694a7a5458b927614b56548708487a122e84b5a4af2250b897104607926354b585467092b289bac29874cbaa45879175c4a182428890b2a4cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m2568.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 49 0xc833448ba241d47181484088a162a8891a2246ca932b49a2b3144d186688a364c3526c40a41d29694c433328cd162e520ad48335252e122e84b5a221d8abc62c1d93220971026c60ab184607926704b1814670872a24a88932a0951025650961e29c60ca2b4a1814c7086aa24288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m2568.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 52 0x50526248d32c4e44339332499102a461102e46101201d4b5914749852a216d68734a201d8aa224488932a49baa3144d18604b1d214d6933c4a5a529e94c433328cd2761520ad48335252e4cca250b8979426c60c42b498d529594b5864a8892b289510258789bac29874ca2b49875286086aa24cf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m2568.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 59 0x244d148d90a1a532c4e2c8d240b8991026460a9182b695102e480752a604ad852d63500ad4033521014b4b852a21cad8734a201d880d622f68a87a2a88903ca448893348a9a53144cca2e46181434b8b0ce42ce26e50a518310ccca33520ad48705252e121e848ba12d686b5a2af1928cc9a1e2ac60c42b4a0749510268b928604b0d64c33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m2568.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0x6419999aa68235a5a56a235a9ada419a92d6a53daa064b044ec4f1b340ecd1b508cd467651d254b4b646a9999266999aba47264a911ba511a96d6a744a9d13a846ea4c9a9bc6c0f1b046ec4c9b133acd13468b92c33528ad9046a4112c102b040d162e49d852c1d520ad48335252d4d4ba435926354a076a0f1b03c9261d4b0d54c3366eb294d6 ++
      wordBlock 18 9 0x123644ad712b6468e91a48da8992a274b1bc6c6f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m2568.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 57 0x1215c69235a28d6a2229310440b9226052d2d999266999aba4a7182a0f6a8982c11bb09c2c6cab34411866468b9261e4a199434b528ad4c356411190466565198666a199c288a5c629c74b040ec2cab1441162e460b928704b0754870662a1c87072221c8a8a91c2a518ab462c470460792670519c29d104a1812c35a5442cc70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m2568.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 60 0x6a2269066a4c42a066440b9201d4a98194a8669819ca86aa21aa897122290f6a511a96d6a71829c64a8982a6f1aa462c0f1b09c2c4ceb34411860528ad4c3564119959466181a0856aaa5c288b144d162e475712761520ad48335252da870721c1c888729c290d6a9182a470a93c6a518ab462c4704b1829d10ab181261d4a1814c7066aa294d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m2568.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 60 0x440b91b5c480752260489c12b594b591427051d254840689c1aba4706b5c88072649ca89a64629d12a8982a4c9a99c2a918ab192c0f1b03dac4c9b133ac6cab1bc91860471d19046661819baa68215a86670a21caa9a9c62ac74b0b2accf1458b9182e4998128704b56598a866e51c87072222a4f1460792635519c1161e498752860a535accf2 ++
      wordBlock 18 8 0x4ad71166664aa1a08da419aa318b13daccc9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m2568.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 56 0x448b9a08d6a2369310480752a6052d2d91aa652a19880666499a6068981aa886b696911ba744aa4c9b09c2cd1346181261e4b0cd4a2b66199a0856aaa5c288a544e9718a9c62c103b0b29162e460b926604b07548705252d4d4b6a1c1aa70721c1c888729c2a460a91c2a4f1a9461281d519c1161e4a5854c336a1829510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m2568.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0x468792a604b591403351d254b4b652a19a666aa21c488712a1c880736aa9d12a9bc6a918b046ec4c9b140ec6cab1bc91860468b91c7449d71434b528ad9046661829044ab1d2c513b33c528704b565482b520cd48705252d919466e51a870721c1c888729c290d6a5462a460a91c2a4f1a9462c4704a5652d6145d7127594a1819bac72aa29510 ++
      wordBlock 18 8 0x69222c2f64b57190666a22292d6a8191102e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m2568.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 59 0x11260a5c49a08da4c429460471812260509c14749646a994a8666499995672a1a1ad68e95aba4709c1c48872649ca89a446a911ba5112a11ba89c2c270b1b2ac6f2b344d275c4a58d959466ea9a08572aa6c510475712761520ad48335252dc9aaa7462a460a91c2a518ab462ccca4a0752d61530adc1aa49d652c35530cd9bac6a6969510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m2568.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 59 0x1a48da4999122e6a2212a6052d2d94a8662019992669819dac6aa21cca8a5b5a98d6a71829c64a8982a4c9aa462c270b1b2ac6f2b34411860498794a2b530d5959466181a8666aaa5c288a544ea718b0b2ac510458b91d5c520cd494b722229518a7462a460a91c2a518ab461181e499c12c60519c1ca884a18129614b0d54c7066aa29510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m2568.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 60 0x4599990666a2229066b3325102e480752a604b591463551d2594a8662019a606aa21c488712a1cdaaa43da9d12a9326a918ab192c0f1b03dac500b1b291860471d19860682169046ab1d2c513b33c5162e475712d59520ad48336a1c1c87072221ca70a9182a470a9462c4704b585aa6072a21161e4987528604a5859bac72aa1cbaaa535accf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m2568.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 60 0x459999b9268235c08d72e4aa3184898128404b5914270646a9999266655aba472a26911ba5c429d12a744ea260a99c2a6f1aa462c270b19c2cd1346181275c661999baa70a21caa9a5c62a718ab1d2c102b0b29162e460b91d5c49d852c1d520ad48705252d4d4b66e51c87072222c0ca460792670519c1161e49d6528604b0d54c3366eb1a9a5 ++
      wordBlock 18 2 0x4ad71122e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m2568.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 58 0xa89d2a2f6b0bd9a08d69181a88da4b591a1e480752a60500cd4b4b646a994a866999aa886b695c488712a29d12a744ea4c9b140ecd13461811a2e50d2d4a2b641199860682169044a544ec5134b075487064651a8706a9c1c87072221c9aa729c29518a9182a470a9462c4704a075aa604a18129614b0d54c3366aa1a86072aa29510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m2568.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0xa419a9310a8192c113440b91c60489812674509c1474952d2d4c2d652a19ca8689c1a3a56aa25c27071221c4a872a26911ba51129c60a846ea260a89c2a6f1b03dac270b1b2ac6f2b34411a2e49d71434b528ad9046656519baa70a21caa9a4112c51049d852c1d646529518a7462a460a9462ad18b33292d6149d652c35531c19baca5442ccf2 ++
      wordBlock 18 8 0x449992b6464999a48da5c49a28d488752764⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m2568.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 56 0x692369260682369066a51991c60489814749646a994a8656b19992672a1a1ad689c1a3a5709c1c488712a290f6a540296d6a7182a270b03c6c270b344d161d641199594b040ec510458b91d5c49d852835520ad494ba54629d18a9182a470a93c6a518ab462c0ca4a0754c2ba7441161e498754c336a69694d6ab1c2cc70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m2568.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0xb0326c113440b9201d4898122704a079427052d2d999266999a074681d9a260689c1aa666ae91c076702a5c1ad709c1c992a5c42a074a8982a918b046ec270b0bcac4c9b1b29161d461811a2e4a199434b528ad90446411998666a199c288a5c62a718b040d162e460b94870662a1a1a5721c1c888722a2a4f1460794670a83c5261d4a181a860 ++
      wordBlock 18 9 0x193924ad71166664aa1a08d696969310a53daa318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m2568.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 58 0x882342b5c066a8235c890769066a8192c113b232acd1b08e902da5115244b4b850ba201d8a87a2cada446e96d6a744a9d13a81d2a4c9a9bc6c0f1b046ac4c9b344c159509d66261d8b0ce42cea411ac10304b5813ac093c425590969448f21252e121e848ba12d686b5a4a33a435a4233b03c814d60a694434b868ba4a2b930ceccf2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m2568.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 53 0x22688b244019aa095729066a8192c11312d2e16d6900ce4688a83daa918b03dac11bb19c2cd1006eb2228da5c62a860b040ec5100557025a510ea848ca8487a12a884b5a1ad6888762c1d928ce4c88a435a9518a9182a518ab46018d608e9442f2872a22235908ce4ca8a7440434b868ba4a2ba5442ac70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m2568.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 55 0x298600957048f1a419816d6116b6102e85b5a201d8aa224235a5b5a9918a7182a500aa462c0f1b03dac270b344027598587a228d89876428d930d69046aa182c51304eb024f109564494b84aa22af18b0764a33932229518a7462a460ab462c47008e9429591152e1ca8888d64a88932a014d686aa22c35a535aac70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m2568.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0x85aa2241da419a9466a9982ccc904bd815ad11526142e8807626358b2a6468892b264ca9a43da9710a64629c64a744aa4c9aa462ac64b03c6c4c9b19c2cd12056541bac09d644baa8587a2288898762aa9933c69046a5c62a860ab1d024f10969448ca123c849aa8487a122e84aa212d690aa290d60635a42f292b2aa0f110b2a4288933caccf2 ++
      wordBlock 18 6 0x9d302b5cb3344275c1134419aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m2568.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 60 0x89a22a900a619813aa066aa2c8da444a9d1baa1c2c113b21c012f605b582b5912d2e16d68807622808aa2240339286e911ba64429918a744a9d13a8982a918b046ec270b344e2288a9c62c102b040ec513093c428f110ea848f21252c49aa8487a122e84aa212d68abc62c1d928cea518b11c2ccca06358454b930ac29a586aa22c35930ce9510 ++
      wordBlock 18 2 0x6d8c16f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m2568.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 60 0xae929712b33441baa09d70235ca419aa064b044ec8700656c1dac08e904daa8407a102e84bda14a88a87a2a888b2a6402b900ce911ba64429d12a83daa500aa462ac64b046ec503b1bc81bac09d644baa90b3aa860ab1d024f109564494b84b5a1ad6a435aa460a91c2a518b11c029591152e423392a20296110d2e1a2e933ca9510ab3c6ccf2 ++
      wordBlock 18 1 0x2b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m2568.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1596 : BetaIrreducible8Modes.m1596.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span2568 : BetaIrreducible8Modes.m2568.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows10
