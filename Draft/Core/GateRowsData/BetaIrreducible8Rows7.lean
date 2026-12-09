module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows7

def input0 : Chunk := ⟨143,
      wordBlock 18 60 0x51ea949aac48bb4089d0234901e26078a918336a91910480d526764ad854270536ab101ec40bb10adc64432035c83c72b61d02a740add19c3468d2535928664b1d12cf1d0b28962e26e50a41d290d4a7a5460b927614a1c14870c4c4316a8d0aa0942e25e50a6354607926704b5854670d1a20961e26eb0a61d29c60cbaa45d7127594a1831718 ++
      wordBlock 18 7 0x3206632a2714add01db44ad32aa49b92⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m3054.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨144,
      wordBlock 18 56 0xc544d47aa526ab11132b6952260489c126764b6954270c446f16d6c80d740add0bcb4488d12a34670d1bcb4b4b2544c9a2b26aa0a61e2a694caa8330cd2866c54431aa8ca5874aa8258b8c7aa499812870521c1494b5352f1310c4c6316a8d1aa0971026c60ab18310ad181e499c146702587897184587928604b0d72718⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m3054.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨145,
      wordBlock 18 60 0x509db2074c81db2674d01db151351eab12d6276509dac2a460c48832a20cdaa440b91910499d1403351b2946f2536ab102ec446f14a8c856f2364c9bc72b18cad874488d1a2746f2d2a20951325c692c744b3c5434bc5443171a254609b94310cd27614a1c1482b521c1494b25e509a1e2ac6129594b5849510268b89bac328ad175c4a183175c ++
      wordBlock 18 7 0xcca9c819b2664d11c09d9231a251792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m3054.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨146,
      wordBlock 18 60 0x32aa547aa526ab1113d0234979229bc4ada5300ccc5ad330ad17944656d2035499d1295b4b591402b509c146f2c42b7111bc52a31712c80d7211bcad8740add03cb4270d12234689d1d24a9a5330cd29a5c5c6b428d29074a43529461482b520cd494b5352f12a8c4c432318d052f42a825e51281d254409bac32ea9175c49d652c35c5d732759 ++
      wordBlock 18 5 0x3447032a272674d123744ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m3054.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨147,
      wordBlock 18 60 0x526a89dac2a460ab612b694c63631bc8ca88489812270499d94270c52a32235d09c34488d12a34670d2d2c9a2b26aa0a61e2b0d4caa8528ad4c35c54432961d0b28962e290d4a5a531ea8ca33458b9182e4a1c12c1d520cd48705252f12a8c4c431318c5aa342a8d1aa0ab18310ad181e499c12c60519c3468825650961e25c6128604a5872718 ++
      wordBlock 18 6 0xc999b2676d123744adc544d47aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m3054.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨148,
      wordBlock 18 60 0xc544d47aac5ab7408dd1aa4ca88336a92674499d94636519d94749536ab10adc52a31712c64431918c80d720f1cac6340a9d02b74488d12a34689d1a374b4b2544c971a4b1d12cf1528af171ac6aa3296126c409b9429694c433328cd1d5c4a1c1482b520cd48705252c942e25e509b18298d52959258789bac29874ca2b45d7127594a1812961 ++
      wordBlock 18 1 0x32674⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m3054.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨149,
      wordBlock 18 60 0xc444b1113d0234a9182ad84c02b300ccc1aa31a20caca330ad195b4765126764b6954270c42b7111ac446f115bc6d732035c846f26f1cad87402bd02b74670d1d24a61e2a694ac35330cd28664a694962e460b92d59520cd48705252d4d4bc4aa346a825c409794499c1281d519c14c2bc5c434688258789bac32ea9175c49d652c35c5c634288 ++
      wordBlock 18 3 0x3266651ea949aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m3054.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨150,
      wordBlock 18 60 0x448b949aac444b1113c4c4f408d26440aa1e2b694c02b300ccc1aa312a0ca88330accdaa44571195b480752da5508cd4daac42b7111ac446f14a8c846f215bc8d932b61d02b740f2d1223454bd2a2095132a694ac35330cd1a2e50d2d4a2bc54431aa8310cd2c1d520ad48705252d4d4b268789b182ac612959268b89bac328ad28604a587434b ++
      wordBlock 18 11 0x32066d11c12266489d1227648d8d2364509db2074c81db1513⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m3054.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨151,
      wordBlock 18 60 0x276509dac29bc4aa1e2b694c6f245e512260489c12674500cd427051bc9474952d2d4daac446f14a8c5c4b2235c8d932b59cad874033d09c34488d1a274749d2d2c971a2b0d51a2e50d2d4a2b530d71510c5c6b428d254609b9429074a43529460a5a54b5671318256b09794268792c60c45709510256509a2e328accbaa45d712759c5d732759 ++
      wordBlock 18 19 0x143adca9932a66c819b2664d11c1179248e972074c81db2674d123744ad330d5135c51eab1113d0ab49792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m3054.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨152,
      wordBlock 18 60 0xc9998c68931a374676526ab1112c444c96d62b694cc2b4656d2035485652260489c126764a56d2d64500cd4676536ab10adc446b111bc52a316d6c846f4033d02a740add03cb44a8d1a27468d2a694ac35330cd29a5c5443428d29074a43529694a7a5520ad494b5352f1310c8c63414bd0aa0942e4a074951025650961e29875161e49d652c70 ++
      wordBlock 18 1 0x147ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m3054.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨153,
      wordBlock 18 54 0xc819b4076d12b549aac444f408d2a878c63531a211a1e489812270499d9403352d2f10adc446f2035c83c7211bd02a740add19c3468dd2d2c94d64a199434b528ac962e26e50a43529695182e4a1c312a8c4c432761d052c971026878a635499c14670c5c43468825c609a2e29874ca2b49d652860c5c634288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m3054.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨196,
      wordBlock 18 57 0xbba435204d63635bc4e81d3a86d3c2d558d956765640d591359d2569025a56d6b5c8c2a6342e8d2a63c2d94bda5cd298912668d9a86e6b5c2e688bbac3440cd4d13840930464e689504458d3167598c20654d1973ca608598d30da3336c4ce41d4d8b93666560cd6c1d8c8ba6c1d9b234b42e948ccba2e570cd661d8e8ba5c33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m3054.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨197,
      wordBlock 18 60 0x94b5a641d9a910b500358d8e48539234ea1b3ad315033548cd5636559d958465a409691a5ad3232668ca163c2d8f2b650339491252f697652648599b2a6a1b9ad326b5c2e688d10339c6139a2541115c7058111634c59c6a5c742de88b7aa368ccdb0336e50e7024d8b936664e0b95c445b1116d4c5b572322e968ce6c1d9b214ba2e35652628d ++
      wordBlock 18 5 0x2644459c625c704dc095836⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m3054.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨199,
      wordBlock 18 60 0x58c0969184c8b9583659c0a641d35204e01d39214e48d3ad31302e4e40956365807566ca5a4096b4c8c91a32668d0ba3d618f68a50f194bda5d9498076648d2eaa4d4d14e68a30818eeaa54d1971d260852d8b8b70236e50e41d39c08eb024d8b936464d9995c445b1116d4c8c8ba5a819b328b42e2ee88d7943ac693d61973466aca5987662ca ++
      wordBlock 18 3 0xd8803a200d836⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m3054.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨203,
      wordBlock 18 60 0x99074dd9439214e48d39b28e9023a468ea1b4ed853c2d4f5915636559d959035644d66ca5a40969598c99a3c2d8f2b6524497652624499b2a6a1b9aa226ac92e688baa958d31671a953465c742d8b8b7022de88b7aa350ccda3336c0cdb134d8b936464d9995833571116c1d8c8ba3a81968ce5a8196b466c1d9b23662853544cd5944e58662ca ++
      wordBlock 18 2 0x360cd322e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m3054.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨204,
      wordBlock 18 60 0x990766c442d204b4a935204e48d3a86ceaca3ad3156365610159035644d68405a565695b8d0ba3d618f68a5d9498074baa93534530464e18230818eaa254d1971d0b62e2de88d433368cce41d39c08eb024d8b936464d9995833571116c445b5316d5c968ce5a8196b466cca2ee88d5033ac693d6159d325cd12eea8e71a4e585661d59d725cf1 ++
      wordBlock 18 6 0x8d19a34469932654d659c0a5c44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m3054.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨206,
      wordBlock 18 60 0x96910b4a92ee90bda23a074e9023a468ea1b3ad313c2d4f6a952335640d59135744d615c5891169025a565695b5ad32302e8c99a3a668ed863c2d8f2b650339491252f69734a601d989126a1b9ab266b5c2e688d10338409386054111634c95346634c350ccda3336c0cdb945b076322e8ea065a3396a065ad19b0766c859b328ba2e4e5865c33 ++
      wordBlock 18 6 0x4cd91530358d2ce41b4c8b96d02⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m3054.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨210,
      wordBlock 18 56 0x75119e95b7ad6ee489569115a745a9113a6655b4556f15644d69026c6b5b44676649e91a7ad72b4a9b49d2e485b9236e4c94e689634c6e695ba2eb535adc334d8b936464dd856c1d6c199ba4676911da7476e51e88dac19ab466b444ee0cabb32aed02bb469b1aa7a216d074b744d5c3359875b9a274112b046b4112d103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m3054.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨211,
      wordBlock 18 55 0x1eb4b569d16a44adc09563659b29691a6c0b9d84677651e91a7ad31eb5cad402d303b7652e244b9236e6caba4693a2e571c1634c59c69ba2e75651e28db5442dc70b840ee2cab9c69362e4d91936664e0b95c445b0756c445b531b9aa6e919d194769d1db94ac19ad113b51d138466e11ad074571d1b8666e68ad103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m3054.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨212,
      wordBlock 18 60 0xb9a355a334f18156d155bc559135a06d68406d119b8406e981bb61749d1d84077651e01d79235e840ad0bab4a9b41dad0f6b5bc6d8d1b7652e01db940d3860571c1634c6e181b9616eaa1d04675652d046b4206dc704d8b936464d9993761560cd5c445b0756c445b5316d5c6e2a6b066ad19aec446c2a5b881b5111396159875baa9ac11ad513 ++
      wordBlock 18 1 0x1eb5b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m3054.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨213,
      wordBlock 18 60 0x5ab296a44761dab666b823566ca5a4696b4c6f6a9d84676649e48d7ad31eb5cb41dad0f6b5206d674b9236e91a573c5d046b4206d4d6b8216e2ca4d8b936464d99937614e0b95644571116d4c5b571b06676911da7476a05db94ac19ad0d1bb32aed026c2a5b8466ee8ab446b43c53866571d1661d6c119b0816e199b9a26eaa5bbaa74206d4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m3054.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨214,
      wordBlock 18 60 0x4e98156f25a86db4407ad25eb4b7ad6d5cf2568cd66405b3296d4b6e6b5d87676901da707a902b666adc093daa559d959135807566ca5a409b1ad6ce89ba606f689d84676649e01d7a075e840ac99ab4a9af6aae302b940d671ab70cee2cab9c69362e4d999382e560cdba8176a05e08d7a236d4f1b740ee0ca570cdb8666e68ad103b544ee102 ++
      wordBlock 18 2 0x56b456a40⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m3054.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨215,
      wordBlock 18 58 0x7952d6ccab51c13a665734566ca5a56db4a96e101bdaa740cdd48176101d91377651e8407ad31eb5cac99ab4a9af2a6e11bb8912e6ca4e1813a2e573c5671a6e181b961b840ee71a560cd5c44599116d4c74651da44769d1db94ac19ad113bb112eccabb4693d61559d1674c6e205bba2b41d2d503571d1b0466eaa5bbaaac11ad513⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m3054.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨216,
      wordBlock 18 60 0xadaa56aca75101e95bad2b55a445a912e518b99113c2d4f181524455b45591357345601d59b29d44479111eb4c7ad72d500b59d2e244b9236e6ca4e6895c7058d31671a6e695d59478a36d594b71c158335711166445b075b1a26ea05da7476a05db9478235e88d7a912d474b740eec444f58556745a075b1aa6ee8ae11a6e689baa9b440ee102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m3054.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨217,
      wordBlock 18 60 0x76901da70ad192b646ad99aec8dbb4613c2d4f1815636559d9591359b29695b6ce89ba606ed85d84676649dd9479111e91aacc0ab4a9b6346d913b7652e302b9236e6caba4695c7058d31671a75651e28db71c2e2cab9c69362e4d9193666560cd5c445b0756c445b531b9aa6ea06d4744e119b8466e205d881b540d38666e19ad4d1b544edc74 ++
      wordBlock 18 4 0x55b5956f2b5c42d712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m3054.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨218,
      wordBlock 18 56 0x5ab295a335a911d8705a56d6b5c6d119bdaa76101dd9479235e8407ad72b4a9b59d2d913b8076e48db940d5cf16e181b9616eaa1d046b4206e71a4d8b936464d9995644560cd5c445b571b0666e2a5da44769d1db9478236b066b4346ec44bb32aed1a4f585b8816ee89d881b43c6d5034e5855c7459875b046ac11ad513⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m3054.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨219,
      wordBlock 18 60 0x5ab2ab0adb5c42d712761dab666b5912e08db9911591357345601d59b29695b76119d99278075eb4c7ad72b266af2a6d674b8c0ae6ca59c6ae2cab9c69362e4d9193666560cd5c445b0756c445b571ba8176911da7476a05db9478236d113b740eeccabb46938464f58556746c6a9b8466ee8ae11a570cdb8666e689bbaab440edc74b73c6e102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m3054.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨220,
      wordBlock 18 60 0x7952db5615734ae4884e9195a44569d16cca761c1da70ad182e08d4e9993c2d4f6a952335a4096b5c6c6b5b84076101e8407ad31eb5cad2a6e244b9102e5034e1813a2e58d31b9a56eaa2dc335b075b0666e6a9ba466ea05d19476911db9478235e88dac19ad4f1b740ee0cabb32aed02bb469681db84695c336c119b9a2ac11ad044b440ed513⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m3054.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨221,
      wordBlock 18 60 0x751c1d44079532ec8d540cd5233573455d9459b29bda275111dd9478571e4447ad31eb5cac99abc60af2a6d303b5402d674b7442e11bb92353a2e571c1671a75651e28db5652e103b9c695c44599116c1d5b1116d4c6ea05d194769d1db94ac19ad113bb112eccabb4693d61559d1674c6e99ad074b51115c746c119baa96eea9d044ac11ad103 ++
      wordBlock 18 1 0x1b460⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m3054.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨222,
      wordBlock 18 60 0x751c1e94b79531e95b55919b4666e6b5d4744f181567655b4556f15644d5d946d119d27475111d9927a46ab500af6aad500b923539a258d31b9a574119d59478a36d510b5652dc704d8b936464d9995833571116c1d5b1116d4c6e6a9e88dac19ab466b444ed474b53c6dc44b832aeccabb40aed1a5a075b1aaad11ae11a570cd661d6e68ae102⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m3054.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3054 : BetaIrreducible8Modes.m3054.Ranked models[3]! BetaPrefixes.p331 57 87 :=
  (((((ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows7
