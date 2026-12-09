module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows4

def input0 : Chunk := ⟨320,
      wordBlock 18 60 0xf6a854c915b4456f11644c5d941891063a5196b630a98f6aa50339491252749520656f19807664859b34b302ed40cf50f1d52075689d5d275903d644f6485da40b691a0d358534c1a6963cf2942066085d4d3357590d5845394153c4655c988766c1d9b2173161cdaa73761d444c654c98a1730a9d846b62850e68854d118d32628dd8a37634c ++
      wordBlock 18 11 0x231a2d88b653a40f3cb5963196946cca94e53362e0d3383da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m3216.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨321,
      wordBlock 18 60 0x99074390214c0c54c915bc463a41921465ad1ad306b5c8ce8a3a6695b4656f19686e601d98912648599a373712ce40b5364d5a2756d1d5bc75749d8d936712da40b691adad3034d614d32508195346608599877534cd5d6433aa0d58454f118d72322e968cf3702cdd875113d4c4f66850ce8a5233cc2a7615cd8c0b668d1534462ca8e8bb634c ++
      wordBlock 18 5 0x2376119696521b94e525b94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m3216.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨336,
      wordBlock 18 60 0xcd998b6362f688bdaa36e90dd1339a34e7953ae9137494f6a95244549d157495744d5d635891169025ad316c2dcd2a75074d5b476244d9217648d2e688d10335344dc3338408ebac4e6893a2e5411157595658d604458d33534c368ccdb0336c4cdb943907536464d99b3161cdaa73761d444f5313d5a07608dd8533635c5a077611a2e8bb5081 ++
      wordBlock 18 2 0x5a695594b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m3216.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨337,
      wordBlock 18 60 0x39e88ec1d4e6ab3066cd998b63636e90dd9439e48e9023ae9139025491152745759166ca5ad33302ecdc4b5074d446f5274d4d936485d9237654cd9b2b6b4cdad70b9a23440cebac4e8b9504458111634cd4d3360442d8b8b7a2368ccdb0336c4cdb9439074e7024d91936665b0756d4ccdc0b5113d8c6b615cd8a14ba2e356513866d440f671a ++
      wordBlock 18 6 0x3b214ec8d37690edad5a64969a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m3216.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨338,
      wordBlock 18 60 0x59e54ba8136a04e6853b075594b2c0b8b6363644cda1b37651302e4dd255244549d157495634559135765162445b193302ed49135274d540f5689d644f6485d9237654c2eaa5304655d65634cce5873aa9d4d3355132d8b8d433368ccdb034d91936664dd8558335b5333161cdaa75681d8234b42ecc2a7668d3544ce61d4e585661dd4207628d ++
      wordBlock 18 4 0xd68ccdda43b6b53b49⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m3216.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨339,
      wordBlock 18 60 0x5a64969a236a0538364e6ab30662ed84bda237650e48539a34e9023ad30eba44c91932664e40957945765166ca5a40b302ecc99b3712d43c75481d59d35689d5b47574cd80776485d9234b9a235344e5954c118b7022de88bb0236e51362e4dd85382e5b5333161cdd87608d2d0b8d7944e1193d6159d3333022eea9386659875675cd4207671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m3216.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨340,
      wordBlock 18 60 0x2ea04da8139e88ec1d4dea939aa5652f3666d458f5a812d8d8bda22f6a8d0333744ce7923a074e9024c91932664d9d93b614f6893daa56345595b5807566cacd2a73712ced875033d520760add9b28b9a22eaa4dc333840b3961d544f62ca2d8b8b7aa350ccdb0336c4ce7024d919382ecdc0b5113d82373302d8c08d5134e1995c33d440f671a ++
      wordBlock 18 8 0x58e8967a236a24ed953b69567925a694b82e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m3216.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨341,
      wordBlock 18 56 0x35a04da812f688bdaa37651302e5491157945891334a9cdc4b5074d540f5689d5bc76b1adad31604458d333961ceaa7534cd544f60442de88b7aa350ccda3336c0cdb1336e50e7023ac0937615591158335711166445b5316d5ccda073761d444f5313d8530bba235e5156742eea8d51339c69396159d73634cd9c6b675c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m3216.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨342,
      wordBlock 18 60 0x35a04da812f688dd943ab28eb4c3ae91524455e51624459b2969025ad735033d59d35689d5b475913d9217648dd95336902dad30dc333840939a258d333aa9d4d30b7022de88b7aa2ec08db9439074e7024dd8556445711166445b0756c44cdaa73702cdd875113d8234d7944f5855674d8468bbaa356515c7459d735103d82176102d8a37671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m3216.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨343,
      wordBlock 18 60 0x2ea04d83336a04e7a23b07539aacd998b6362de48bb6137650e42d3a408e91a4ed855244549d158d15656d5c6459b2b3266cd2a73712ced875274d540f5881d923766cad9c48baa958d333aa9d544cb62e2dc08b7a22dea8da3336c0cdb1339074e7024d8b936464d999382e571116c1d5b1116d4ccdc0b631accc08d5944e1993961d8d33671a ++
      wordBlock 18 5 0xec853b234dda4d522569a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m3216.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨344,
      wordBlock 18 58 0x36a0537aa4e5275b132f688e68d3ae9157945606d595bcc0bb3881d5a27574cd62075913d9217648ddad333aa9d544cb7a22dea8d433368ccdb0336c4cdb9439074e7023ac09362e4d9995644560cd5c44599116c445b5333161cdaa73702cdd87608d2d0b8bba23540cd794559d1674ccc2a7674c2eea8d5134e585675cd4207671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m3216.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨345,
      wordBlock 18 60 0x5a694d6814e6ab36662c6a8b6362f688d0333644cdd943ab28eb4c3ae9132464c99957945656d69025ad335674d5a2756d1d644f67122e688dc333840b62ca2d8b8b7022de88bb0236e50e7024d8b9382e571116c1d5b5316d5ccdaa73702cdd875113d8234bba235e5138464f585567459d31681dccc0b611a2eea9386659d735103d8217671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m3216.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨346,
      wordBlock 18 60 0x5a3296ccacc19b3561ce2a7514c2c6a8b4a92f688bdaa3686cdba43744ce11a3a074e9024e999507454911527456345595b5891169025ad316b5c5b0b7302ecd2a73b61d41d35274d52075881d644f6244d8d936b4cdad70b9a23440cdc334e8b9504458d333aa9d4d335513350ccda3336c0cdb94d8234d5035a077611a2e8b8d5134e5876085 ++
      wordBlock 18 13 0xbd9236a24ed953b69734895a694ba8136a04ec1d4c8b939494e6a9614c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m3216.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨347,
      wordBlock 18 60 0xcc198bda22f6a8dd943ae91302e4c9995244549d15794576516244d41d3511bd49d35674d5a2756d1d5bc76485d9237654cdad336b5c3440d3a2e58111634cceaa7534cd8110b7022de88b7aa368ccdb0336c4cdb9439074e7024dd855644571116c1d5b53336a9cdc0b3761d444f5313d8530bba235e513d61559d0ba2e35651675cd440f671a ++
      wordBlock 18 4 0x35a04da814c8b937aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m3216.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨348,
      wordBlock 18 60 0xd4224b6362f688bdaa35bc4dd9439a34e7953a409302e4f6895244549d157495640d59135807562445a40b34a9d49135274d52075689d5b475749d9237654cda217691a2e688d103370cce1024c11939a255d65596358d33534c2d8b9362e4d91936664dd856d4c5b5733161d444f608d2d0bb30a9d846b628535650e61d571d1661dd42076102 ++
      wordBlock 18 8 0x2f648d6893b69569a539a1531615652f3666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m3216.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨349,
      wordBlock 18 60 0x5a688d68139a1736662d8d8b79235b44d6f136e90e68d3ae913902540cd524455d25601d5891166ca5ad335074d446f5481d5a275749d8d936485d9234b9a2353453a2e54111575958111634cd4d30b62e2de88b7aa368ccdb1336e50e41d39c0936464d999382ecdc0b3761d444f608dd8533631a4e11b30a9d857363022e8b8e61d4e19b5081⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m3216.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x45d7126d14a4414c335358e1a2e86d322cd18b3c62d95909824da2254009518258d89b9426e90a50029694a5ad31c48ca33458b91676461011c6447571274949d8528404a1c12c2d520ad48405252e123684a0212d68aa262af18b076428090aa24a1b93348c51031c68c7a2461811c74475322aa98ab44961e49d652c35928aca595521821288 ++
      wordBlock 18 23 0xa6352ad852918530ad4daa8687a427092b2a4b4b936a8c70232c0d1646471122a818b214948825b389b4c29874cb6332ea916ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m1272.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0x6a655a9a5728adcaa872d8dcba272eaa9488a535aac70ab346ad10b3182cda2458b91636461011d5c49d8528404b0b5481b520ad483352101494b662019a6466e51a0ad6a101a8706aa25c888a41da9440a54629c64a9102a4c9a93c6a518b046eccd247531904666181a0856865690cea71d2c1034587927594a1812c3566eb2951072181c9a2 ++
      wordBlock 18 27 0x2a485a92b5471a498d5467051b29ab59706a9cb4ba8075166647111a08da419a9470b044ecd02b3469175c4987526d14a4412d95531c14d63536899b4c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m1272.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 18 60 0x86aa21ace86d321bac8b3462cf1909824b639368a94cea535aac70ab346acf1ab656cc60b368812d604bd8135c04e9024f10952425590958425a5096b448ca1234848f21252c49aa8487a123684a0212a888a022a898abc64a1b928ce4ccaa54029c64a9102a470b046ec44088a222aa9a411a9c7490a224a2b933c812ce0965449631268a12ce ++
      wordBlock 18 26 0x646022700a460295910bca1b5c876524233932a29daca8076a0f1b00aec0f2b12a22a81a419ac113b340814880535828600a34429950a69442ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m1272.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 18 60 0xb3182cda2c587b16cec5d7326d1c9c43434bd0d8d9076661019880662a19b9466e91a1a5686b5a8706a201c840721c1c992726aa9076a5102a440a91c2a4c9a93c6a518b046ec500b332accd2c4a0312a8c4d7320adc8a032300c9d272761d046f42a8d1c49986068215aaa9a411a90cea71d32288d040f471a66eb1a860a5442ccf2c9d674288 ++
      wordBlock 18 22 0x641999a44669d29066b044ecd02b346b208dc9a0726a966a21a9956a695ca2b72aa1cb6372eaa94cea535aac35ab3c6ad95⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m1272.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 18 60 0x533814d605440154c0565029100a5861a2e86a221ace8b3464b639368b161ec5c63174cc5d732710c9c634260d0d8c135c04e9024f10952425590969425ad1232848f21252c495b126aa121e848ba123684a0212a888a022a898b0764ccac4c031318c8a032689c9d87414bd0aa3471288a222aa9c8217471a8b0d64a2b933c824d11258f134c ++
      wordBlock 18 22 0x869921c64114404563c41181910064621d94876b24233936ab101ec40bb2035c8567403388aa22c85c9a0726a9d1c081488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m1272.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 18 60 0x4a4412d95531c14cf25368b26d1c9c434260d0d8c9500258d89b9426e90a41d290d4a5a531400ca1b328cccb1b458b9184047591274949d8528404a1c12c1d4b0b5481b520ad4833521c1494bc4a0312a8c4c63135cc82b72280c9a272761d046f414bd1c48c71a461832085d040f416325440961e26eb0ca2b458792759c9d64a51029657134c ++
      wordBlock 18 21 0xc480c49db43032ac60c4a8499c14daac45732159c89c11870c823726a9d044f47022522096ce32e88cbaa45d31175c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m1272.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 18 60 0x4e6895c2b570cd5dac59875663559d723a1e8e8ba3b59970ce5cf1988d6628d98b2a62f298d30b6362dc48b792368ccdb0336c6cdb9436e90e5ad39c08e71239e48eba44d8b936464d999376155d25595b571115c64575916c645b5716d648cbda3a898eb263cd296a265ac99b0766c859b2366cad9b328e5953aeb157598f3c8b61e5b0d65a2b ++
      wordBlock 18 54 0x2d224b4c92d584b6895a44969925b44a526494d9253a496990b5595a3c8b42e2d2a4bb6135204d50335bc4e6ca3ad3138464e4093daa55b455d9459b29681d5a40a3b618f68a5233949d25d949891262859ad70e5a539ea9594b5757232d68ebc4ba2e2eea8d42b35344d51335650d5ac4e07938664e5653961⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m1272.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨15,
      wordBlock 18 60 0x6e199b91a6ed65d0a9746b1e074ac07ab102b40aed513b76b2e044b81d1362e4d8d936464d99937494dd855749560cd595b571115d645b0756c2d5b531b9926e6a9ba816ea25da64769d1da8976e51e08d786b5e9927a911ea64ac19ab4c9af44ad113b446ed4c9b53c6dc64bb192ed12bb469582b5658de9a27aeb2b4d1af3c96c7476aa6ec74 ++
      wordBlock 18 50 0x7857166646e225d14bb9695bb1a4e34968d25b655d1947646ddb1376d2eb466b832ae5adbb236e5954f68956d155bc566ca5a075b1aa6e205bb61740cdd8817644de9027ad72b4a9b43c6d444b9112e485b9235594b78656b0ceaf329381e4e5855c2b570cd661d598d5667459c69b01e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m1272.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨17,
      wordBlock 18 60 0x98b2a62f2ac46ad02bb52a6d513b76b2e074b8216e0f20cbd835490e34839920e6a8536414e5054f115524635c18e9065ad1a64a3a818eb265a1b968ce5a8196a265ad196bc66c1d9b2166cad9b34ab066ac3dab4c9b444ed11bb5326d4f1b7112dc64bb192ecca0cb3834d114d3053ac1965469a28c87a3cf2ad346bd1a8eaa6b046b5346dc74 ++
      wordBlock 18 43 0x38c994e925a4496d325b6496e525d649ae926d64ad19ae41d0ce8858d11640c654c1a46a3b61949125d949891262859ad72b4a9af68ad0f1b807438ca14d7055611652c63941969632d6ac33839590e58455ac18b2a3a2e8ed665ca9989d2628d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m1272.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span3216 : BetaIrreducible8Modes.m3216.Ranked models[3]! BetaPrefixes.p331 120 136 :=
  (((((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)))))

theorem span1272 : BetaIrreducible8Modes.m1272.Ranked models[3]! BetaPrefixes.p33 0 9 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input19 (by decide +kernel) h19))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input21 (by decide +kernel) h21)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input22 (by decide +kernel) h22).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input24 (by decide +kernel) h24)))))


end Seven.GateBits.BetaIrreducible8Rows4
