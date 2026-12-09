module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows20

def input0 : Chunk := ⟨304,
      wordBlock 18 60 0xb4656b5adb5c4ae10b6f6a9d1737650dda8177651eb4cac0bad033b49d2d913b8676e70abb42b3702ced87648ddad71b02b6e50dd03575216b02bb40d6d485b70573163ce50f3b63d40d5b8806e991d07676649e8587a261ea89ad402b528b5402e508cca033300ccd135300d5c4b615bd8a036749af4ab5173d4dd357717817ab12bb817b312b ++
      wordBlock 18 2 0x7b5335b44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m3114.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨308,
      wordBlock 18 60 0x8caa23dac992233328cd4a36488da463695b0cbb839aa0f6a85394153c455711644c5d9418e70659d1a3286b9c8d3a656b195bc6601d9a9726b5c9b237302ecc89b372acdd87601dd8237635cd92343b638ed8e50b59807a66cecc58f601ed9b3833640d6b452f6193263cad948da52b09a82e6a89d4ac357121a66a3226d4dd357718e88e5c15 ++
      wordBlock 18 7 0x6318194606cca1b6706d9d9b6703528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m3114.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨309,
      wordBlock 18 60 0x1734a6a81da56c3daa153c46b5c96a0664859a9726b5c9b0766cc2cc89b36a9cdc0b3761d5a075903d8d736485d9c0b69028ed8e503597216601e9887b3163ce40f5035d5217605e0ce9035ad1634864c18ca023c2594a0252f69734a62809a86f32a0ccc033364d4a035330d5ccb63000d30438c218e1065851a30b5133d45cc558518b1a3a23 ++
      wordBlock 18 1 0x5330⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m3114.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨310,
      wordBlock 18 60 0xce0af362e154006300194203daa153c46b5c8f6aa640d9b2773902d55075943d8d736702da46b6b5c8c0ae50b59521662469983a66cece50f5035d983833840ce9035ad14bd864c91a56e32a0948da528094ac262809a82e6a999ab2730adcca833344d4ac35300d846f62800d3a435410e60853841650c63848ea863cead5ac7670a0e50c5585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m3114.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨311,
      wordBlock 18 60 0x8ce9365000f6885d948c0ba3da2940ce56b196ac6624499b2b3702ce40b5953d92376702da40b6b4c0ed8c5d951891a302b942d6660ecc0af3903ced8f5035d983833a414b1859921930465498f2b6523694ac252c69734a6a0b9aa273364d4ac35300d5c4b67490cb9834e90e30854c11963468c28cb1a32e68f38b56b1d5d4462c698b1b50b5 ++
      wordBlock 18 3 0x231a59465632a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m3114.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨312,
      wordBlock 18 60 0xd922368980e6a83daa149d054f11644c639c19676302e8c8ba3ac19684e5a8196b465af1989126b9c9b2366c9dcd507372ace40b5943d8d73648dda46b6b5c17656302b952165c859807a621ed5217601e0d6b452f616348654119526328094a026a1bccc033344d4c035330d5c4b5732d9a2767490cb1834c10e30855411a668394318b1a5c15 ++
      wordBlock 18 2 0x96e526488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m3114.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨313,
      wordBlock 18 59 0x5d020cc0052d6154006300194003da214e5055711765256d19a9733902d49d35903d8d73691a0e40c5d9519b3a5035972165d959807a66cecc58f3903ced8f5035d5217601ed817b66ce1664864c91952469438ca02523694a0262809a86e6a89ccc033364d4c036689d9d2432e60d5045374155063ae18f38b5771d8d13670a0e50e3a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m3114.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨314,
      wordBlock 18 60 0x18c63621e0d4a33328d64435912d8c636918da46c3da20f6a85d9418e72322e96a065ad1975525d949ae326b9ccdcab3761d454f5354d92176b4c0ed8c548517656302b97216601e9891a66ced5217601ed9b3833841634859821952632a08f0b63ca594a026280cca0332a0ccd9367490e60853841654c63841963469828cb9a3aa1d5d445585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m3114.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨315,
      wordBlock 18 60 0x8ee926298d54036488da26039aa0f6a854f118d7232668f6aa5a8196b465af197152609d98e126c8dcc1bb3541cdaa73702ce40b5741d640f635cd92376702da46b6b5c0e40e5485ce50f54850ce9035ad1634865491a56e32a094a025cd298a0332a0ccc033344d4c035330d5c4b5732d9a2767490cb1834c114d1054c118e1065858ea845585 ++
      wordBlock 18 6 0x1b46a6b8414cc065088c98233a4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m3114.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨316,
      wordBlock 18 60 0x194003cea0f6885394153c45d948ea0656f196bc6609dce40b5953d8d73691adad705d958c0ae50b5972165d959983a66cecc0af3903d40d75485d983b66ce0ce9052f61664864c91a50e32808f2b6523694a0252b09734a62809a82e6a99ccc033364d4ac35300d846f6280d9a2434e90d50453441654c63441963632e68f38b57510e50f50b5 ++
      wordBlock 18 1 0x3300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m3114.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨317,
      wordBlock 18 60 0xed843daa14910539418e72322e8f6aa5a1396b465af19807662449ad326b8ccdcab3902d4d5356f1d654f66cad9c0b691adad3039030ed8c5d951891866ce8c0ae3b639807a621e99b3b3163ce40f601ed891835ad94b1a6a1b9ab273300ccd935300d4cc35732d9d2432c60d30454c11963468c28cb1a3ce2d44cf575118b1a5c1598b1b312b ++
      wordBlock 18 6 0x94e525b948ce923ba49485b5656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m3114.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨318,
      wordBlock 18 60 0xd40035280f6b06300194023260949c03daa155c45d9418e725a139a9726c1d9b2366c9dcdcab3902d52075903d644f635cd9c0b691adad7039030ed8c5d958ed8e5035952165c859807b3903ced8f601e0cd9035ad1664869438ca023c25948da528098a026a1b9aa273300ccd135712d8a0367490d50453741650c6344d5dc439438e88e5c15 ++
      wordBlock 18 2 0x174083300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m3114.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨319,
      wordBlock 18 60 0xcd89b695b0f6883daa176525481976526a5c9ae333226cdaa73761d49d35681d654f635cd92176b5c0ed8c5485176565035972165d959807a621e9891a66ced40d75485d817833840d6b459821664864c98ca023ca58f2b6523694a0262809a86f3280cca833364d9d2432e60e608537414e10595318e1065858c89b5374d5d475771156163a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m3114.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨320,
      wordBlock 18 60 0xd585b5910d644b6318da463691b0f6a854f118e706485949125a13976526b9ccdcab5033d8077608dd9214548517656302b942d6548597216601e99b3b5035d5217601ed983b66ce0ce9035850d6b452f61664864c98ca023cad948da52b09aa266ac9cca0332a0d4ac35712d8a0366890d3a4398214e1063841961469828f3ab56b11561750b5 ++
      wordBlock 18 3 0x3621eccca35236⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m3114.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨321,
      wordBlock 18 60 0x8caa264880e3a83cea153c656b196b46601d9a9726c0d9b07734a9cdc0b5113d5b47635cd9c0b6902dad703b631891a3b63942d6601e9887a660ecc58f3903d40d7660e0cd9052f619324695b8f096523694ac252c69a82e6a899ab273300ccd935300d5ccb6300d9a2434c10d3a438c214dd068c28cb1b5374d5ac7577118b1a3a2398b1b50b5 ++
      wordBlock 18 3 0x5330154006500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m3114.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨336,
      wordBlock 18 60 0x5ad673328cd2a334add8c6364882f6a8d6b136c4ce19d3a468e99a4c99936664dd853daa545cd6b5ccc3bb3266cdcab3b61d444f5913d8237648dda46b6b5c2c0acb12b340d4d43537654e6ce4e0ad605ed40d7605e2d0b4b5282d6b4d61635c48d7924f0953c644f5915616559d9681b5a161695bd4ac0eb9cd5ac4ba23398395c15cc4af50b5 ++
      wordBlock 18 9 0x137aa58d7336662f6b0ea894c981336455e495870⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m3114.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨337,
      wordBlock 18 60 0x36cccdb8439e08eb844c99936664dd8539824f6a953745891169025ad716c445b573306ecdaa73702cdd875481d5a0756d1d8d736485d9c0b69022e40cbb03350d4e01e540d5601e5891b3163ce40f3b63d40d75485d817b62c62d400b5ad358d8d73239400ea1b4e1013c254f59156365614168585a56f30adccc035280d856f6300d44ccba23 ++
      wordBlock 18 8 0x36a04ed8437614bdac35e08b7aa2ea84da33⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m3114.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨338,
      wordBlock 18 60 0x35ac4d6f13640cda3336c0cdb8439e08eb844c0b936664d9b93daa540cd534455d055d4458d116b5c5b1116d445b5333266cdaa73702d52075541d92376702da468b02b2e40cd4354e0ad50355891b3943d40d75485d9b38bba435400ea0b4e1013c2d4f19158405a101695bcc2b73300d846f6280d8c00e40dd5ac7609dd9c28e60e5983b50b5 ++
      wordBlock 18 6 0x58d70dd853aa6532644e1a0bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m3114.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨339,
      wordBlock 18 60 0xd54036488d9224b4a92eb84bda235ac4da334f689527457111678a5a4096b4ccdc0b5113d82376702da40b6b4c2c0acbb0337655382b4e40d5035576556246cc58f5035d891b66ce2d0b4b5002ee90d73235e48e5004e1013c2d558d95656559d958405614167495a10330adccc035712d9a24e40d39e28eb8c55d455953d44cce60e5983b50b5 ++
      wordBlock 18 6 0x2f0b4bda43aa2552765a52f34a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m3114.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨340,
      wordBlock 18 60 0x2d8b8b7aa2f6a8d8133684cdd943a66932464d8b936464f4a93daa54d1156d15751163445a66b3702cdcab3902d49d356d1d923767022c0acb9032ec0cd48537655382b57655601e5891b3943d5214b42d2d400b5282d6b4d61635cc8d79239420ea1b3ac6d3840559d958405614167495a50f3280ccd1357125604f5133d8277670a4e50f312b ++
      wordBlock 18 7 0xba8136a04bdac39a24ea99d4bdb6318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m3114.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨341,
      wordBlock 18 60 0x39a24ea99561c356762eb84bda2376513266540cd534454dd1678a5b5133481cdc0b3902d49d35481d5a07648dd9c0b691a2ec0cd43535214dd954e88d503557655601e59b3b3163ce50f5485d807b605e2d400bba435400d63635e48e5083a86ceb1b4f0953d6459d25681b5a1616943ccd935280d8a0366893ae3157515654f57512e88d3943 ++
      wordBlock 18 4 0xd51c0ba8136a04bda4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m3114.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨342,
      wordBlock 18 60 0x37650e91a3a668eb4c4d9b939824f6a9524457111678a5a4696c445b533302ecc1bb36a1cdcab5113d4d535481d5a075953d80776485da46b6b4c2c0acdd9539b39302b4ed8d601e5891966cecc58f3b63d5214b42d2d4a0b5852ee90d61635c48d7923a86d38404f591561659d256840cca83611bd8a00e58d39e28eb8c55d45595357057312b ++
      wordBlock 18 9 0xed9dd991933645ad24b62e2ea84bdaa3684cdb84⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m3114.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨343,
      wordBlock 18 60 0x3aa6538684f51159105734b34a8d8a60b7aa2ea84bda236c4cdb3336e10e7824d99938c24e4093daa54d1156d15751163445a4096c445b533306ecdc0b3902cea875481d55075681d5bc75943d8d73648d2e40cbb035891b5485d8918b5002ee90d50035cc8e508559d9585059d2568405a56f30adccc033344d4a03611bd9a24e70ad9c293943 ++
      wordBlock 18 7 0xec9d35a04da813b610dd8536440e689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m3114.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨344,
      wordBlock 18 60 0x5a628bc2d3aa65336456648bae12f688d6b1368cd3cea4f68956d1560cd634459e296d445b57336a9cdc0b3741ce40b5481d92376702dad70b02b2ec0cd48537655302b4e0ad5035cc58f3903d40d75485d9b38bba439400ea0b3ac6d3d6459d256943cc2b73280d846f615bd8a03630055d455953d5ac75751d8277670a3983939435983b50b5 ++
      wordBlock 18 1 0xdc85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m3114.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨345,
      wordBlock 18 60 0xd41db5500d595b65002c0b8b62e2dea8bdaa3684cdd943a6693daa549d1678a5ad316d4ccdc0b372ad444f5153d5bc76702da468b02b2e40cbb0337655390357655601e5991966cecc58f3903d8078b5002d6b4d61635cc8d7924e101567656101585059d256840ccc033364d5c4b611bd8c03674939634e78a3ae30eb9c55d45595357057312b ++
      wordBlock 18 5 0xed9dcdb18bdac549d9694b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m3114.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨346,
      wordBlock 18 60 0x39a255792561c0b7aa2f6a8dd944c99936664dd85534454dd163445b5133266cdc0b372ace40b5274d52075681d8237648dd9c08b9032ec0cd43535214dd9538079382b4e88d503557655601eced8f5485d807b605e2d400d50035858d79239420ea1b3ac2d3c2559d25681b5a1616943cca033344d4c035712d8a03668955dc751732e88f312b ++
      wordBlock 18 3 0xba8136a04bdac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m3114.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨347,
      wordBlock 18 60 0xd99196b592f6a8d48136e10dd9439074e7823ad31398254911537459e296d5ccc1bb3226cc99b36a9d49d35481d5a07601dd8d736485dad30d43537654e6ce540d5601e5991966ceced8f5035d5217601ed817b66ce2d614bba4358d8d7924e1013c254f59156765610167495a10330adcca03628039634e78a3ae3157515654d5d54d5d44ba23 ++
      wordBlock 18 3 0x354703b6173561⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m3114.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨348,
      wordBlock 18 60 0x566496918da460baa12f6a8d6b1368ccdb8437650e7823a46932664d99939824f4a93da24f6a95244cda0736a1d40cf5481d80776485d9235302b4e0ad503557655601e589196646d40d75485d807b62462d0b4b5282ee90d61635c48d7924e1013c645585958405a06f3280cca835712d846f6280d9a24e40d3ae7356b139839660ecc4af50b5 ++
      wordBlock 18 6 0x58e7139aa4c9913868564415982⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m3114.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨349,
      wordBlock 18 60 0x2f0b4ea89cd2a35500d922364892d898b62e35ac4db334c99936664ed855374589116b5ccdc0b5113d5b476b5c2c0acb9032ec0cd43539b393b63540d5605e589196646ced8f5035d817b62462d0b4b50035400d63635c48ea0b3a86d38404f0953c645595958405614168405a161695bcc2b73300d5c4b6300d9a24e40d57150ba233983b50b5 ++
      wordBlock 18 2 0x36ac4ec1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m3114.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨0,
      wordBlock 18 60 0x318d8c6ca31bc8cb4b45b59181b46441195b470b51d94476b1263649bc5281b4a56d2c644b5912da5518d946ca51d254c2d536aa1a1b86d721c2d8734a1d94888da22f68ad662b618b69642f692a264ac992d2e4c2d936a8ca7445aa62d1a252a496d126d64a676319d8cb4c45b451cad49bc9291a4b6894cad86c6e2b1b8b68a427492d324dac ++
      wordBlock 18 55 0x94e94a66a437426e70a41d31ea91d5c49dc54833848ba2af19282e4cea2ad8cc4ad31b24c6ce4646d1d924765546ce51bda1d95876b622768ad8e2b64251a0965629180a732311c118a84a2612ca5522214c6c86a66231890cc24b0b250b495ad25b58971225e489a1b26d70a63629bc4ab1b2ad84aba4310b4c5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m1656.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

theorem span3114 : BetaIrreducible3Modes.m3114.Ranked models[3]! BetaPrefixes.p331 107 136 :=
  (((((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append (((ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9))).append (((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11)).append ((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13))))).append ((((ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28))))))

theorem span1656 : BetaIrreducible3Modes.m1656.Ranked models[3]! BetaPrefixes.p33 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input29 (by decide +kernel) h29)


end Seven.GateBits.BetaIrreducible3Rows20
