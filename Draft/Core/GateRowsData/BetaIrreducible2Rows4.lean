module

public import Draft.Core.GateRowsData.Suffix21122
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows4

def input0 : Chunk := ⟨320,
      wordBlock 18 60 0xd6b43da214bd85913176523c2d8f2b63da29491252f6976526244992166a1b9ae733280cca833481cd2a73aa1d49135280d5c4b5913d846f6280d9217648dd9b2b691a176b2301e940ae60b599bcb391ad80d766f20d324399218e9065ad1a64a3a898eb265a0b96a265aa19b2973712d9c4834e914e1069821a66a3aa18f3ab56b1153a7512b ++
      wordBlock 18 17 0x256ced583b56ceda46350ee0f6485b9c1b6546da58f057360ecd85b3636d646c32460d2043585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m3492.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨321,
      wordBlock 18 60 0x1640c66ca1a56c6b5c8f2b652c699b2a6a1bcc89b3246cc99b34a9d640f5913d856f648dda40b6b5c0ed6466f28c07a54e9982d666f2d40af54a9d85cf6274d8cc034c914d9063641a34a32368ea263ac98f34a5a0b9686e5a2396a266c259b34b36b1cdc4b3732cddc75364d8d9032c60d30434e914dd232268cb1b5173d4dd054e918dd360b5 ++
      wordBlock 18 12 0xda56c63301b3486cea8db5a6c640c9183b610f3a8524414b1852f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m3492.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨336,
      wordBlock 18 60 0x3ac6d32664ed8556765765168585a66b3266cd2a73b61d49d3611bd856f6b5c2ed64d02b353a4ddac39bc9305e4e6695dac58dd166f259dc7305eced6754a9d85cf6274d9bcb67712d838b6162d8d8b7923682cda2339c48e7924d83936164d9d9595b5b0956c2d5b1933689cdac73712cddc75364d5a24e40d3ae7157715604f5374d44af60b5 ++
      wordBlock 18 12 0xd5b3b56762c67750ee3a88d536455838b5ad2f6a8d91339b28ea1b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m3492.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨337,
      wordBlock 18 60 0x3a408ea1b4c1b932664f0955244559d958505640d59135a06d68405a409695b5a60b3226ccb1b3481cd2a73aa1d49135280d5b47601dd856f6485da408b01e2ed64ddac380d5305e58dd166f2cc17b3b59d52a761332d8d8b7122dcc8da1b3688cdba439c48eba44d95936765b0956c545b1916c6c5b5933771d456f6712571535133d4dd15c6c ++
      wordBlock 18 13 0x3506e3b694edad54d9163642ea84bb612f688bdaa358d8d9033644ce01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m3492.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨338,
      wordBlock 18 60 0x358d8d6b13a82ceb5c4c0b9306e4c91932664e6093daa540cd56365a101695b5a6096b4ccc0bb3246cc99b34a9cd5073aa1d9b2b6902da46b6b4c2e468ba99352a4d4e9376b0e6f24ed65502b580d566f2cc2773b59d40af54a9d80d4b60e2d8d8b70a3682cdb0b36c6cdba44d8d9374955d25595bcda2736b1d446f57495650f56b1d827760b5 ++
      wordBlock 18 14 0xd5bdb506e36a64dac93b694edad549935264d6a275b0bd6d30b5852ea84bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m3492.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨339,
      wordBlock 18 60 0x2d3a4bae1358d8d6b13a408ea0b4e4093ce24f3a95244549d156365610166ca59e296840cc0bb30adccb1b32e6d49135274d4c035913d9234d02b352a5502b59bcb54a9d89d366f22d838b6362de28b79236e30dba4390b4e7924d83936564d9d937494dd455d645b1533689cdac73712cdccb3749cdd476712396355751d44cce732d82d76732 ++
      wordBlock 18 15 0xbd954f6555076549c36b4bd43b8ec2d3b6955b4c58d916da5cd95b3a89d6d30b4c1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3492.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨340,
      wordBlock 18 60 0x3604cdd943a86d3c2d4f4a93daa559d958505a06d68405a30969435a6696b4ccc0bb3541d5b4756f1d9217648d2c078b99a2ea64bb59340acd12b376b1301e4e669502b576b1627459bcb301ecc2776133d89d0b6162dcc8da1b36c2d36564d9d937495b1533689cdc2b3712cdccb5689d5d24eb9c5650d5c54d44cf5344d8274e732d44af6732 ++
      wordBlock 18 9 0xb9922ea24da893b654edad4e64b36562d6b4bdaa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3492.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨341,
      wordBlock 18 60 0x35204d6d139214e9023a86ceb1b4f689503355b4569435a56f3266ccb9b3300cd2073b61d49d35481d9217648dda408ba99380d5305e4e1616374cc17b3a99ced676173d89d0b78a2de48da1b3688cdb0b36c6cdb8c36e90e7923ae9136364dd2537514ddc557495656d6d545b593370acdd273751cddc756893ae3159435654f5374d5d47609d ++
      wordBlock 18 12 0x35b3b56ce2f6953da5d59db64812db58eda54db595b4c5b6975b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3492.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨342,
      wordBlock 18 60 0x3a468ea1b3ac6ceb4c4f4a9524456101624459e29691a5a609699acc0bb30adcc99b3481ced875244d4a035481d654f611bd89136485da46b6b4c2e468d12b352a5301e4e469399a540af54a92d858b78a3686cdb8c36e70e7924d85937494dd45581b571916c155b1b33712cdd273751d82b7671239614e58d3ae30eb9c5604d595357553512b ++
      wordBlock 18 11 0xeb63dad8cbdad3b6956da52d0b4b5852d6b4bb612f688d616⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m3492.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨343,
      wordBlock 18 60 0x36a64eda53b6b55264d6a84b5ad2ea84bda23644ce48d3ac6d306e4c9993daa54d1156765614159135a56d6982cc99b3300cd2a73541dad30ba992ed64ddac589d3309dced6754a9d84cf6274d9bc8b70a2dc48db0b36c6cdba439c4936564d9d937495b1516c64cda273712cdccb515bd5a24e5855650d5c54d44cf5344d8277634439cc95c6c ++
      wordBlock 18 4 0xd5bdb506e2db58da89⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible2Modes.m3492.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨344,
      wordBlock 18 60 0xd6c2cb4812d3a4d63635ac4eb5c4f0b5503354d1156d158d11678a5a50d695bcc2b75953da40b691a2e468ba992ed64d02b352a4d4e939bc93b59540ad66f2cc2773a99ced67502bd52a76035d8ac0b78a2de48db1b36e30dba439e4937494dd45595b575916d545b59336b1cdc2b3751d446f574939034e58d5650d5953d4d1356b1d827760b5 ++
      wordBlock 18 9 0xbda5cd2a0ec2d3b69536d64de29399256d33595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible2Modes.m3492.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨345,
      wordBlock 18 60 0xcdbdb612b2d304b5ad3a408ea1b4f0b55244559d9678a5a10168c25a469699acc91b32c6ccc033b61d5bc75732d640f611bd9b2b691adad30d12b4c079391a4e669502b576b3301ed84cf6274d9bc8b6162dcc8b78a2de48da1b36e30dba4396b4e7924d9d937494dd456c15cdc4b3749d9c48e58d3ae30eb9c5604d5953d44cce732d44af6732 ++
      wordBlock 18 5 0xbdad3b69536cecd95b3676⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible2Modes.m3492.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨346,
      wordBlock 18 60 0x37650e4853a408ea1b3ac2d32664ed853c2d4f6a95173559d9681b5a50d699acc99b3481d49d35481d9217648dda408ba99340acd12b376b1305e4ed65502b58dd16771cc17b3a99d85cf62742d858b6362dc28b7923686cdb0b39e4936164d9d95749571916c255b593370acdc4b3749cddc75364d5a2757495604d5943d4d13609dd44af6374 ++
      wordBlock 18 10 0xd59db64813b094ed953b6b553645a648b5ad2f6a8d813⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible2Modes.m3492.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨347,
      wordBlock 18 60 0x3a86d306e4f6a950335491156d156101681b5a161695b5a60b306ecc91b32a0cd2073aa1d49135280d8077615bd9214b01e4c079305e58dd3301ecc17b3b59d52a76035d85cf62742d8d8b78a2de48da1b3688cdb8c36e90e7923ae9136364dd2537514ddc5581b5656d6d545b5933749cdd473771d456f60ad39614e58d3ae315953d5dc55c6c ++
      wordBlock 18 12 0x2f654d6ced59db6481d41b8db4c3a88ceda556d316da5d6d30bae1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible2Modes.m3492.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨348,
      wordBlock 18 60 0x35bc4d9133a468ea1b4c1b932464c99939824f4a95244558d958405765166ca5a101691a5a609699acc0bb30adcc91b3266cd2073aa1d4ac35712d644f601dd846f648d2e468e6f24c079391a4e669603559bcb54a9d80d766f22d838b6162d8d8b7923682cdb9c36e90e7923ae9136164d8db3689d446f671239614eb9c5604d5c6cd44af60b5 ++
      wordBlock 18 12 0x4f65756f6d43b8eda55499169925b4496d2ad6a275aa12d6b4d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible2Modes.m3492.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨349,
      wordBlock 18 60 0x5682d63642d304b4e935ac4d90339b28e9023a82d32664f0b55244559d956f15610158505a06d68405a56f302ecc99b32c6cd2a73b61d49135903d856f648d2c078bb59340acd4a94c179502b58dd166f2cc17b3b59d52a762742dc48b7323682cda1b3688ce7124d95936765b0956c545b1933689cdac73712d9c495c54d44cce732d82d76732 ++
      wordBlock 18 10 0x35b38bc2d39ac750ee2dac4ba8936a24ec253b0b55364⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible2Modes.m3492.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 18 60 0x25b589b5c290b4a500296b4ab59312a0c50031bc8c7123286ccb1b32d2d167645b591840464611c64476b126f149d2528404b69546f25206d48405256e123684a0212f6876b2227088a022b598b2b62da590a024b4b2522096ce269909b4c29100a6d131100cb6345b39188049b4529104b65548805368a130086d3223008b656426092d8e4da2 ++
      wordBlock 18 58 0x313a5199a88dd0ab4c31b451da251b461da28ad30978a4b5524ae129034a5082ad70c6f1476a946f15204d48508489a12a0876aa2b5c291a1489884cc0961625e48c52831e291858498d92c254b5921a1b88ac24a0b92b264c2d292354913849989508299d8aa64311a1160e46261285051a254cad86c6e1d1288cc22c1590a809500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible2Modes.m2034.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 18 60 0x49bc527494a10129184b0b52da55256d4daa64079902e661019880664619b5c66e91a01d680d5a1ad6a101a8806a461c02b72101c88072d2e901ea40ba9076a43da9500a76529daca8076a035a9326a500ab696c02bb00cec440b12a2c500b334acd12b36a916ce4620126d14a4412cad4b6554da266d31a9106ab25cb63a5222ad95b056ecda2 ++
      wordBlock 18 54 0xb13a51da251b45ab4ca768946b172a86ac545254dc850a76aaa50872b85ca23a9506ac1546161281b518d9985866649a0b572a26905eab192c4685240d491352469c9037244ea485a9235160e4626127514a1414689643b998d2683d9a850703d9cac9a7552ad64b05cec54945b591910464611d64476511dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible2Modes.m2034.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 18 60 0xa9236acadb1200181b088d8281b108da1b1b8744a23308ac6e2c159288e4d2aa456e9508a856ead64b05cec549b338812f604d901918089c025ad109c044a81256e1d94876b222708ad662da5909c24a1b92d2e4cd2a407a9500a76b2a035a9402c02bb00cec11bb12a2c5000522029101098213008b656426092d8e4da2a5222ad95b056ecda2 ++
      wordBlock 18 55 0x22a5c0666848508768a2b4ca768a4ae1ab15012e604d10152810ac049431254e12e6876aa2b5ca76aaa03386c2c1226090344813a9506ac1506648236488ac24a0b92b264cada54a29c54a744aa076b14a012460499818800923424a9092b428400a20048401220049031244e12468499a1274871922240a5202a485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible2Modes.m2034.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 18 60 0xd1e29901e640b9984066201991866d719ba468075a035682b5a1ad6a201ab596ad85c02b700cdc88072649cb4ba407a902ea41da90f6a51029500a76b2a01da80d6a440a9326a500ab696c02bb00cec440b12a2c500b334b101ec40bb1300c4d9316d6c80772035c82b72280c8c032689d00af4033d046f4300643d9a9107234a9488b056f4260 ++
      wordBlock 18 47 0x1ab8ca738b47516ad329da2d1b45cae1ab553178a7288eac15c58399898682d6905eb11a32330d04adc91372c6ea48dab2b6c480c491b1266c59db2240643b9a0f66a141c0f672b26915ba54229d54a856ead64b05cec549b338b11adc5e4b219dc8e932751d06b742a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible2Modes.m2034.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 18 60 0x50b42236108d8442d8744a23308b0564b0b9338a4d2ac46b71792c867723a4c9d4741add0a83478a04bd81918089c02549096b44270112a048d21256e128084bda1dac8898222708aa262b5990a024a1b936ab101ec4a0316d6c80772035c82b72270c8a0326f1d00af4033d056f4270d0a001488090b42910109822300909824b63c5b3b4260 ++
      wordBlock 18 52 0x666848508ad3346d1874aa4ae1c5c28152809634285810ac0495384b9a2b5cc4a821b0bc5e281226090344813c583823641132622b08b0964ac9c42b722b0d04ac12660610018800640024850923424ad0a10028800a40048801240e12468499a1274889024240c49131246c499b1274c89034240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible2Modes.m2034.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 18 60 0xc5e4b219dd06b742a02540096d626d709ba4290b4a500296b4a6f12ad64c50031b28c712458d91918471911dac49bc528404b69546ca51bc94840536ab101ec40bb1280c5b5b201dc80d720adc89c32280c8c03402bd00cf411bd056f4280d0c0346f225100967625b38a44031100cb6345b39188049b4529104b6554880c5b3b21add09834792 ++
      wordBlock 18 48 0x313a747512ad30c6d14768b46d14b553170a29034a50829634ab5c51b254813521414953c4a8346f1c58389712314a11616461612c254b59322b0c8cc3412bd0ac0a48d4640149035344b1266c59d89508299d8aa64311a0ca234583918984a14128984b0554689532b711ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible2Modes.m2034.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 18 60 0x4f2b556b1562015c6c8cc023a998f4aa63009ac6cb4812d8d8b7122de48bb6135b44da1b36c6cdba439214e48d396b4e6ca3ad30eb5c3ae9136764dd253da255b4556f15606d59035644d595b5765166ca5a4096c2d5b19232468c99a32f68ed863da28f6aa524496a265d949ad326cad9b348bb59352a4e6f24e4695dac59bca3b59976b26274 ++
      wordBlock 18 60 0x8f6566b632d858b70a2ea84d7713682cdb8c4d85937514f3a9670a5b0956c549682e5aa1971526b9c9b0966ce22d958d4e94e6696ca596c2e63742d0b4b5ad3a86ceb1b3ae71563655dc55c545a06d695b8f0b63cad8f3aa523694bd8b6ce2db58db4b36d8d36ce4db596d955b6965b4b96d325b639b6566da535100d67639100e7323a9713880 ++
      wordBlock 18 7 0xb5855a50e52c635b38eb634f65556ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible2Modes.m2034.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix21122.fits)
  all_goals decide +kernel

theorem span3492 : BetaIrreducible2Modes.m3492.Ranked models[3]! BetaPrefixes.p331 120 136 :=
  (((((ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3))).append (((ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=125) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=126) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=127) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7)))).append ((((ModeRow.Ranked.leaf (j:=128) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=129) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)))))

theorem span2034 : BetaIrreducible2Modes.m2034.Ranked models[3]! BetaPrefixes.p33 0 7 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input22 (by decide +kernel) h22))))


end Seven.GateBits.BetaIrreducible2Rows4
