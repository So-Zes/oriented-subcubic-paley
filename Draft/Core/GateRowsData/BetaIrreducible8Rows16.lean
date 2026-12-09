module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows16

def input0 : Chunk := ⟨112,
      wordBlock 18 58 0x499b40f1d1bc419a2c8d3019aa08d7044f18b2371112c48bb162ec8237411308e9025ad1132445491256e1b5c872b61cd2c82b7215cc8d932635c9a374033d02a740add1a27468d0565442ce8b0cf161ec8217261d095642561123c8494b8487a122e84b5a1ad68b0772161c9d861a1e908cc14d60a6961a2e928ae4c33933cb434b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m1110.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨113,
      wordBlock 18 57 0x45100957048708b237162ed044c19920a46044a888bda428092d2f102ec5b5b215cc8a172363c8d932670c9a23415bd08cf4303d19c346f2d1c4015100a1822288931c3161ec8a3412d60557025a51232849aa848ba1ad6888762c1d928cf12a8c4c4316a8d052f42a8056b21a1e872a22235908ce4ca8c5c40434b928af2718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m1110.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨114,
      wordBlock 18 60 0x4c60255c111c044f11156c4870123c7162ed0c4019100a46044c9116b4495b8a9822a88909c24a1bc40bb1280c4c031364c5b5b201dc8d932635c9a3740a9d02b74270d0c03468dd1d242860868ae228d90a364c35931c3161ec82072288c9877428d05570255909584494b8abc62c1dc4aa31310c858415ac888d64a880535a1aa8928ae4aa8 ++
      wordBlock 18 4 0x869821c60c49801860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m1110.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨115,
      wordBlock 18 60 0x113c44870122a21ad28887b162ed0c4019920898025ad0a46044c9113384549848da1b5c8734a223692a264ac9c40bb1300c80772035c89832300c98d7268dd0c0b468dd1c43471205654286086eb2228892aa64baa933c72085c8a23275c09564256110ea848ca123ca121e848ba12a884b5b1310c5aa321610535842ca933cb1718c9c634288 ++
      wordBlock 18 5 0x49108b693274c86ea819aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m1110.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨116,
      wordBlock 18 56 0x869802518123c64af1c58b81992089802918109c044c984bda1cd2889822a888b2b62da592b27115bc4c0316d6c80772035c8c032688d00cf4670d1c401510868af161ec82172288d040c12d6093c448ca123c8494b126aa121e848ba4ccac4aa31310c5aa018d60a564454bd1a2029a586aa24a2b930ce4cf2c5c632718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m1110.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨117,
      wordBlock 18 60 0x946048f1c444f122ed044f4702052a019100646023a4093242918113261cd28a87a2a608aa222ac9908da4ac9936ab101ec40bb111bc5c4b211bc85732363d00af415bd08cf4303d1a2746f2d1c4815100a1824cf1c5c6b275cd1c68135c093c42561848ba12d686b5a4a33c9d87414b0a564454b8687a4233c4570434b868ba1aa892aa3434b ++
      wordBlock 18 8 0xc499b2674c9d334076061831103c8d30235c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m1110.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨118,
      wordBlock 18 60 0x1144019aa095721ad28b2371113c82374310052a018d20664825ad109c0495b909c2428092b271712c80772035c8c032364c9a274033d09c34689d1bc815100a58e1bac88a224aa992eaa4cf1c8217228dc9d734103d1c68135c04e50155c1252e12a88b0764c88c4aa31310c4c632318d052c15ac872a24aca0a6962c358b3c64c33c5d732759 ++
      wordBlock 18 1 0x21260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m1110.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨119,
      wordBlock 18 57 0x21c608b590255c121c048f192bc7162ed0c4019920a46044c98aa222da5c5b5b2300c8d932670d0c0b4670d1bcb471005440286088a364c35931c3161ec8a34155c093c425610969448f21252c49aa8487a122e84b5a4a33c4aa31310c4d7316a8d0aa018d60a56442f21152e1ca8888d64a88932a3171086aa24a2bc9c634288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m1110.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨120,
      wordBlock 18 60 0x121c048f193327162ec82374149052a019180656c25ad0a46044c91133845ad1256e1a1b8734a1d94876b22a608aa224daac407b102ec42b716d6c5c4b201dc82b72635c9a3740add1a27468dd1bcb4712d1d2415950a1821a2b933c7171ac8217275c093c425590969428f11252e4a3392bca4ccac8584454b92a2014d686aa22cf1928ae4aa8 ++
      wordBlock 18 8 0xc419a1a608764a2d648b69018600946044f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m1110.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨121,
      wordBlock 18 60 0xc58b8195b066482918109c0495b84a021b5c8734a1d948898222808aa262cad8b696427090a024a8992b27115bc4c0316d6c807720adc89832300c99c34033d19c34710d1c4a1bac88a224aa992eaa4cf1c82172288c9d73410304b5848ca126aa122e84b5a2c1dc4aa31310c5aa32761d0aa018d6d1a2029a58b0d64288930ce4cf2c5c632718 ++
      wordBlock 18 5 0x491386ea819aa86b4a2c8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m1110.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨122,
      wordBlock 18 60 0x66a8235c0946048f192bc71112c48bb208dc8d734113d0c4c14a808e902918113261b5c8734a2a888b2b62da592b2710adc446b201dc80d72363c8d93402bd00cf40add056f42330544042ce8b0ce42cec82174102d040c139404eb024f10956448f28487a12d686b5a2c1dc4d7029591152e1a1ec457029a510d2e1a2e86aa24aa8930cf434b ++
      wordBlock 18 3 0x22b64c499819a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m1110.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨123,
      wordBlock 18 60 0xc419b2674114402518095722c8dd044c14a8096b444a8116b622808a86e4a8992b264b4bc40bb1712c85732285c8c032364c9a274033d08cf4303d1a2746f2d1c4b474905442228892aa64c35933c7171ac9d73410304b58155c096961ad6888762c1d9322312a8c4c431318d052f42a808e961ca8908ce4ca8c4570434b868ba2c35933cb2759 ++
      wordBlock 18 1 0x21b92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m1110.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨124,
      wordBlock 18 60 0x66a8255c113c62c8dc444b1113c58bb41130664825ad109c044c911524495b8765242709334b102ec446b1300c5b5b201dc8d932635c9a374033d056f4689d1d26228d8b0ce2c70c587b2081c9877410304e50155c093c4255912328494b126aa12a8888762c1d932224ccac4aa31310c4d732161c9d8415ac08e961ca8932a014d60a6964c33 ++
      wordBlock 18 2 0x8718340f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m1110.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨125,
      wordBlock 18 59 0x22ba4d03c444f1121c048a8d044c1992096b42918113244549848da1b5c92d2f102ec85732364c98d72670c9a374033d08cf4670d1bcb471005654286088a224a2ec82172288d040c139404eb024f10969443aa1232848f2126aa12a886b5a42a8928cf12a8c4c431318c5aa321610635a1a1e908cf115cc856414d610d2e1a2e928af2718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m1110.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨140,
      wordBlock 18 60 0x31224c6f1463491912474491d92476a94d92d03c4cb134591b12d6c82374089d02374113d0c4c96d6296b4aba4459d9195b4b695495b536ab10adc446b215cc8d93268dd02a740f2d056f468925358961d328b929634a6952c33533cb208129074a43529694ca33458b9482b520cd494b250b89a1e4a074961e268b89bac29874ca2b4b0d7434b ++
      wordBlock 18 2 0xc419b1666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m1110.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨141,
      wordBlock 18 53 0x31066c599b10d6d044ca6362ae90c48831c411c604a07b1300c4d93215cc8d932670c9a234670d1bc8a61e314411866498792866530d7228dd040f428d25460a43529460a5a5328cd182e475712c1dc4aa31310c5aa32318d0aa346a8256b09a1e519c0951025650961e268b8a718328ad2860531c34288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m1110.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨142,
      wordBlock 18 53 0x31066c599b40f1c4358ca884656d1c60c40bb268dd02b74300d1a27468d268ac9aa831440c51332aa11860471d32085c8a37428d25078a51829694a7a5310ccca33458b91d5c4b075482b520cd48705252f12a8c4c431318c85872318d0aa0942e26c60a6352ac60c42b4b1809510458792860531c34288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m1110.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨143,
      wordBlock 18 60 0x5244340f126e494d49c435b12d6d05274310296b4ab612ae90c6ca4611919104a0792d6451d254daac40bb2035c8983268dd02b74300d0c0b468dd1c434712253589baa461811c744a1992cf1533cb2085c8a2342ca25078962e26e50a41d290d4a7a5458b9182e475712870521c312a8c4c431318c8c6346a8250b89710519c0a7184a1834288 ++
      wordBlock 18 2 0x32a24cac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m1110.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨144,
      wordBlock 18 54 0xc5998a4882aa23122ec4b5b4113252a0ca884b69716d6c89832270c9a23415bd1c409513268ac9aa829878c51331c68caa84619928664b0cf2085c8a234103d0b28c43331ea8ca33458b9182e4a0d528704b07548705252d4d4bc4aa31310c4c6316a8d0aa09b182ac61281d519c09510458792860c9c634288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m1110.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨145,
      wordBlock 18 60 0x293c4aa36c435b12d6d044f4313250ac94a82a878aba43122118404656d1d94499d126f14b19146f2521014daac40bb111bc5c4b215bc85732363c8d932689c9bc7415bd0c0f4689d1bc89baa31440c513328b91860471d1275c4b3c54cf2c5c68951826e50a518310ccca33520ad48705252f414b2ac612d61254409a2e26eb127594a183175c ++
      wordBlock 18 8 0x2aa20cac94764b1266c8993274cc8d309b92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m1110.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨146,
      wordBlock 18 60 0x476ab274c26e4b1112d044c94a825e48aba431220c4a831400c79232b291c60474411dacc4a032364c9bc74033d02b740f2d09c34689d1bc8971a26ea8c51049d7129a54b0cf2085c8a23275cd040f428d25460a43529460a5a54757127614a0d5482b520cd494b5352f12a8c4c431318c8c63414bd0aa1281d25440959426eb12759531c32759 ++
      wordBlock 18 1 0xcac9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m1110.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨147,
      wordBlock 18 52 0xc599b1266c48b8a63632a211c60c4c032300c8d932688d0c03430226aa0a61e3144ccaa84619b228dd0a34a41d290d4a5a5310ccc7aa328cd162e460b91d5c4b075482b520cd494bc4aa31310c4c63135cc5aa32318d0aa346a826c60ab184a5652c60519c0951025650961e458792860531c34288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m1110.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨148,
      wordBlock 18 58 0xc41989ba24764b40f1533c49b925352710d6c82374089d02349a1b296b4c4883286cca884656d1d944b5914daac40bb1712c807720adc9a3726f1d02a740add1a27468dd1c489513268acc5103144d1860471d12cf1533cb2081c8214a5a529e94c433328cd2870520ad4833521c1494b250b89b182ac609510258789bac298752860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m1110.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨149,
      wordBlock 18 59 0xca8932b252dad32aa49b922abc4c6a84599b1112c48bb12d6c9d9341132ae911846464412d645256d4daac4c032670c9a234033d03cb467026ea918664a6952c33c82172288d040f42ca258b89b94458b91d5c4a0d52870521c1494b5352f12a8c4c432318c9d8742a825c41281d4b585467026eb0a71832ea92759530cf175cc9c634288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m1110.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨150,
      wordBlock 18 60 0xd0bd8a4f12abc54ccac444b12d6c4c4f208dc8d6f235cd02374113d0c4f435b250ac94a82a878aba431220c4a832a2119104656d1c2b4b58d2da5521014daac446f20adc846f215cc8d8f2364d02b740f22544cc5103144cca2e461832085d0408951826c409b9429460ca334b075482b521c1494b2ac61281d254409a2e26eb12860530cf434b ++
      wordBlock 18 7 0x310662ad90cac9476491daac4bdb2264⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m1110.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨151,
      wordBlock 18 59 0x11d92476a9274cd1bc7234c26e4b10d6d044f46a925e48aba4312211c60476511dac499d146f251d254c2dc40bb1300c5c4b215cc8c032363c9a27411bd09c3428026ea8c51031c69275cc5c6b228dc9d73428d25460a43529460a5a5328cd1d5c49d852c1dc4aa31310d0aa097944b1812d61254409594268b8ca2b49d652c35531c34288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m1110.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨152,
      wordBlock 18 56 0xc419b166629a351daac444b41132540096d629400c488312a11c60519d9495b536ab102ec5b5b268dd02b740f2d09c34300d1a27468d314411c744a6972081c8217228d25078951829074a5a5458b91d5c520ad48335252d4d4bc4aa31310c4c63135cc8c63414bd0aa0942e298d5281d4b180951025650a61d49d654c70⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m1110.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨153,
      wordBlock 18 54 0xc419b166631224cb13c435b12d6d044caba431e48cb1b32d2d281e51d254840c4c03215cc8d93268dd08cf4670d1a3746f2d1c4894d64618118664a19b2288d040c9b9429074a43529694c7aa328cd162e460b94870c4aa31310c8c6342a8d1aa0942e268792635519c0961e268b89bac29c61261d4a1834288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m1110.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨196,
      wordBlock 18 60 0x2d584b5a52de94ba363ac0d5646598b5682d5a329694b5b4096d4b8f216521b94b5a5394969125ad69706cb5ad35204d63639234e5ad39a34e7953ae913902559d956f155d2559135656d5d1359d2569025a46a32668cbda3a668f2b63cd28f68a5274989126a1b9ad326cad2eeb0d4d14e688da3336c0cdb944d91937619b328ba2e598765c33 ++
      wordBlock 18 10 0x2d344b4d6358793c355a68969a594d2e534c9a8acb436⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m1110.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨197,
      wordBlock 18 60 0x2d6b0b6362de48d63635c48db1b36e90e48d396b4e6ca39e48eb4c3ae9139024f5915846575915d9459b2969025a4696c2d5b59232368ca1632f68ce8a3a668eb3a3cad9491252f294bda5d94989126a1b9ad726cad35440e5953aeb139a2571c232ce2de88b7aa368ccdb1339c09362e4d91936664e0b95c445b0756c444e11a62853565262ca ++
      wordBlock 18 18 0x35b5a5b63358793c3594d326a2b2d694ba3639c00eb035757166408f216521b94b5a5ad69720262d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m1110.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1110 : BetaIrreducible8Modes.m1110.Ranked models[3]! BetaPrefixes.p331 40 70 :=
  (((((ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows16
