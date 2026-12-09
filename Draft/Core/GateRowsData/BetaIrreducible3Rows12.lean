module

public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows12

def input0 : Chunk := ⟨7,
      wordBlock 18 60 0x31ea8cb33461a119104656d291851d25486884a621b5c8734a226088a6222f690bda4cad25220970a26d30a6d149b4529104b1514da286d32426092a864ca525400a50029420a585296b4c50032c6d16764610127494a10148405250d495b84a0212c684bda22808b2b6428031420c70a32c2d1656461411c6c88a822a998b29495084a14242a0 ++
      wordBlock 18 12 0x4b5321da292b44a48d32c4d16665244e12668b2349b5c2ae90c488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m1332.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨8,
      wordBlock 18 60 0x25e48a4352ac6cab592ae90c4a846461295b4b695463651e29482b520cd4c2d84a6212d686d721c2d8734a1cea88bda2c9d25220978a32d8d26d14a54d2d548682e2ad190b9a4ae192d8e4da2254009ba4290b4a50029420a58d31400c79232c6d16364b0b549435254e123684a0212e688a02428031c291d5488ac242b09282c950825839160e ++
      wordBlock 18 9 0x146e931585198a4b510c4e951bc4ab944a4014751⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m1332.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨10,
      wordBlock 18 60 0x25898a48545998a43531221162e464612870519d94749520ae122e84a621c2d876b2226088a622b61909c24b4b936a8948825c28a6164753126164a4412d9586d32426092d8e4c2525400963629400a508296b4c50032c6d16765204d49438489a128088a022c2d90a009528258589b9c314a0c70a4585918584a1612c253288d2c158b0564a23 ++
      wordBlock 18 3 0x11daa88dd22a5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m1332.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨14,
      wordBlock 18 60 0xa732ac023ab2b51c2d476b128704b591480b520ad4870525cd901e646b59b946a2c1aa646ad85c033705cdc870a44ae9518a73aa9d12a80d6a19da9462ac64b00cec076b03dac488b1326c4e9498594c256a441ca2372d8e9488ab656c4605204daa8972649c99aa719116164616127714a161905e682d5a19da417a9528b04aec528458392c15 ++
      wordBlock 18 5 0x11daa666a9cab151d859a0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m1332.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨15,
      wordBlock 18 60 0x680d5ab596ad85aba4705cdc868722a1c9aaa744a9daca817aa076a84cea470a94c2aca5b11c2c530b36a9265649b4529104b1514c2553689ca2372a85cb63ab15116364759128405206d4840521414858641d9984066201a88072141c8807260a9076a51029500b14011850461611c6c4b095905e661619a5ca417a906ea71b2c4684a141a850 ++
      wordBlock 18 10 0xa76891daab008d16264599949137286d901e662a1a01d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m1332.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨16,
      wordBlock 18 60 0x72d6e9066a90351918498d929184b695463651c299b5c6ad65aba4702d5c1ad721a1c8a872d2e911ba80d6a0f6a846eaca5ab696c02bb03dac4e9b34294da266d31caa1b1182cda2458d918404a1012c2d521019880686b5a8806aa25c8987260a90f6a51029500a7192a440a93a6a500a9422c50066261a09d682d5aa99a71b2c4684583a9508 ++
      wordBlock 18 10 0x47609ab4ca768aac8d6ad729d1ab13c516664b0359066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m1332.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0x4b695482b520cd494b530b5902e66649a07668695aba4701d9c0ad721c1ca0b72d2e9d12a91c2a4e1ab696c033b03bac488b12a2c4e9b14c126d14a4412d9572d8e9488ab15116764759128404b0b59076661019ba46a101aa8972101c8507264a90f6a51029500a9306a500b1102c500b34491656461411d54682d690ee45839285066e31a850 ++
      wordBlock 18 12 0x463291da251b45cb136662947516ae3290e6a7112a58dab2b6cd02⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m1332.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨18,
      wordBlock 18 60 0x68236a485b3409162e4a56d482b6407991ad66669ab59701d9c1ad72d2e901ea44ae9daca81daa19da91c2a530b00aec4704753126564a442ac54ab65516764610128404b0b548405250d9076686b5a8806aa25c84072141c89872649c99aa51029500a9102a508a94a2c440b1402ccd2458591850661419b9c68275a19db04cec5284a1429508 ++
      wordBlock 18 9 0x12d4451b454d026ad31ca1372c4daa7445c2a9d0a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m1332.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨19,
      wordBlock 18 60 0xb008ec4e146401194351d45ab8c45b59287051d254870640799992680d5a8706a971aba4705cdcb0ba8076a470ab696c033b042ec47045b3926d14a54d2d54530954da268655ca2372d8ead95b118116365206d49435254d9076662019a646a201c85872201c992a54029c64a9402c500b334918584a1612c2564179aa99a4179275166e329508 ++
      wordBlock 18 5 0x146d151b25178a64636910b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m1332.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨20,
      wordBlock 18 60 0x68635ab8ca738aa485a9635181b4b695494b536a9901e66461999a6a991aba4721a1c98a72d2e901ea744a9d94a9462aca5ab69516ce4a04d29104a54d4da26a441caa172d8ec4604610127494a10148135206d4840662019a64686b5a88072201c9827264aa440a94a2c11b458591c6c47551906e66e71a19da54a29c6cb11a2c5284b056cce2 ++
      wordBlock 18 8 0x51b45cb13a8695178ab019ac0e6b13859066⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m1332.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨21,
      wordBlock 18 60 0x5244d9066a419919184656d2da56ad65aba4701d9c1ad721a1c8a872d2e911ba83daa470a94c2aca5ab696c470b14c2cdaa4753126d14a4412c5453689caa1ab152c460b368928405210148505250d984066201a1ad6a201aa8972261c982a41da9440a54029c64b046ec500459591850471b1989868275aa99a41ba9c6cb11a128506a1429508 ++
      wordBlock 18 7 0x12d4c51b45ab4ca7689170aa74291666⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m1332.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨22,
      wordBlock 18 60 0x6ae329ce2a903516d6464611c2d4a4612da5518d9478a520ad4833530b5999266d71a1a56a2c1aab16ad65aba4702b5c8a872c2dcb4ba446e94a8a734a9ceaa80d6a11bab696c02bb03bac4a8b13a52d5468655cb63ab65516364b0b549436a201c8807264a90f6a5402a4c9a93a6a500b046ec50066261a09d682d5aa99458399b8ca5422cce2 ++
      wordBlock 18 13 0x11da251b451d926ad72c4b0b13c5c1a5a742ac4e146401290051d45a18d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m1332.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨23,
      wordBlock 18 60 0x51d45490368635ab8ca738acd02458b92da5520ad901e646b5991866669aba472d2e901ea446e9d2aa76b2a076a91c2a518ab696c47045b3926d14a4414da272d8e90ceab15118404759127494a1012c2d5206d4840641d99840686b5a84072101c9927266a9500a9402c11bb1102cd1245859185066e71a19db04aec133b14a1285066e31a850 ++
      wordBlock 18 5 0x11da251b45ca1345e2ac4e1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m1332.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨24,
      wordBlock 18 60 0x459991900a9216cd02458b91c2d4a1c1482b521c1901e680d5a8706a991ab61705cdca8972d2e902ea744a9d2aa76b2a076a8676a460a91c2c033b11c126164a4412d9553095a9107288dcb63b1181167649d2548135250d9880686b5a8806aa25c88072649c99aa54029c64a9402c5004616127714a1612c256417a905eb04aec5284b0569508 ++
      wordBlock 18 4 0x6ad31170a51d86c023⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m1332.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨25,
      wordBlock 18 60 0xb008ec4e145899ab8ca7389287051d2548686407998a8680d5a8706ae91c033705cdc868a734a9daca81daa470ab296ada5b11c2cdaa49b452d5453095a1957288dcaa172d8e90ceab65516364610128405206d48405254d9076662019ba46a201c85872201c9827264a9440a9102a468471b12c2564179985866971a858a417a9c6cb11a12751 ++
      wordBlock 18 2 0x45e2a9cca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m1332.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨26,
      wordBlock 18 60 0x5202d4daa64079919d666699b9468695a8b06ae91c033721a2911ba54629d12a80d6a0f6a846ea518b00cec0f64a4414da266221a91072a8690cea5222ad95b368928404b0b548135206d484066101a1ad6aa25c88072609c9927266a90f6a5102a440a91a2a4c9a93a6c11bb11011616471b1906e66e71a0b5a54a29c6cb11a2c528458392c15 ++
      wordBlock 18 6 0xb13c59066a5182a40d4b6954636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m1332.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨27,
      wordBlock 18 60 0x51d86c0237286eacadb3409482b530b5901e6a991c0ad705cdc8a8a744aa05ea91c2a530b03bac4a8b13a6c5304995929104b1514c2566221ca2372d8e90cea5222c460458d918404759128404b0b548405214148585256d9076661019a646aa269500a9306a4c9a93a6a500b1402ccd24616127714b095905e66971a0b5a4179160e4a141a850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m1332.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨42,
      wordBlock 18 60 0x8e529cca8b23413940656c1992066682858112a048f28485a121e870b61cad873aa22708abc62b59909c242a892b26912ba51629d12a74aa9d94a80d6a05ea82d6a11ba9162a518ab192c02bb1222c4c9b13a41488109821a0b9089a4b639309690cea5222ad95b118024e91266a2a898b2b69c6488ac22c2590ac2905ea54a2c12b8b0564a23 ++
      wordBlock 18 10 0x112d4125e091c048a88ad722b9c8b592ac5cb02d6c4f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m1332.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨43,
      wordBlock 18 60 0x6200485012200490390902c113051a015ad06160191008cc023740a160446886d721cd2889c222f68b0764cada5162a035a817aa076a83daa133a94c2ada5b11c2cdaa0a14029108ab464b63ab152cda204bd8138404e9024c10961425ad848da128084a8212c688a022cad90a0290f6a51029500a7192c4408b296905ea41bac46890a824a23 ++
      wordBlock 18 6 0x8768a4250a76882470111c29daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m1332.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨44,
      wordBlock 18 60 0xa40049038491a22408b0362c8da419a9460a903418980646022f60a56c44a884a622c9d9332aa035a8276a0b5a846ec02bb00cec0f6052221a0b86d32426092a864ca5a433acda204bd813a4095242585096b449431256e123684a0212b088a022cad90a029440a7192a440a9422c11bb110222b08aa664ceaa41ba9468b11a2c508b33aa42a0 ++
      wordBlock 18 10 0xab234235c121a048a8a746ac4f1a732a9d0a06608248d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m1332.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨45,
      wordBlock 18 60 0x8738a224088b1a9ce2a9036c113052a0199208cc044a811524458d8734a22708b6964b4ba734aa0b5ab696c02bb00cec4a8b13a414880563428500a44029538682e1b4c8ab462d9592b864b639368a90cea5222ac5404b1812f604e9024c1093a4258d1230848d21254e123684ac212c684b9a2c2da5102a500b110222b0a43bac133b33aa4ce2 ++
      wordBlock 18 8 0x87688198a08d5018400910044c1121004903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m1332.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨46,
      wordBlock 18 60 0x614018980656c199a089c02330109c043301152445ad84a621a1b870b61cd288a622af18b2764daaa407a902ea44ae9cd2a7652a01da81daa09da91c2a530b00aec470052222ad1ab152ad9504b1812f6096b448c21234849431256c499a84a0212f688a022a898b0b642809286e90f6a51029500a9102a508a94a2c440b14029528b04aec528 ++
      wordBlock 18 11 0x22394909424ad104c629d0a092342880121422c8d9284e9470⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m1332.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨47,
      wordBlock 18 60 0x8dd023a411524497384a621cd2875522236889c222988b2764ac99332a90d6a51629d94a8076a076a846ea458a91c2ada5b01dac470b1324148805634426010b9a1b8c8ab462d9592d8e90ceab656c46004d10136404dd025490963449431254c495b8489a123684a02228090a024a1ba54029c64a9402c11bb14022ae1a417a4a23a5422cce2 ++
      wordBlock 18 13 0x2ac8d066282394a732ac4e10640028800a40049038b2341394062601918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m1332.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨48,
      wordBlock 18 60 0x8e90259d11524498a84b5a1cd2875521d9492d2e4cad9332a901ea446e9518a744a9d2aa76b2a01da846eac64ab296c02bb1324158d0a440295310b9a1b4c86e322ad190b9a4aa192b864b63a433aad9504b98138404e9025850963425ad1254c498284a0212a088a022ac98b2b64280a5102a440a91a2c11bb110222a0b04aec4688b05642a0 ++
      wordBlock 18 12 0x88e521da28ad322b8c08d5222d68b55019828738814a806648199a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m1332.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨49,
      wordBlock 18 60 0x1240e2c8d909029066a5182c1130626019180656c227008cc043301152445ad8734a227088bda2c9d932b6911ba744aa0f6a846ea470a94c2ac64b11c014880a14029108ab46426092a864da2b368812c604e102585096b449431256e128084a8212c684bda22808b2b64280a5102a440a91a2c4408aa66906ea71529c6cb11a2c50890a829508 ++
      wordBlock 18 5 0x21da2909429d0a092344850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m1332.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨50,
      wordBlock 18 60 0x84a6212d68734a1d548b27642a8a446e94a8a73aa9d94a80d6a09da82d6a0f6a846ea518ab696c02bb12a2c4e905220158d0a54c42e68682e1b4c8ab462d9590b9a4ae192d8e4da2a433aad9504b9812f604d1013640950425490963449431254e123684a0212b088a022c2d8b2b64280a5402a500b046ec50088ac242b09282e90eea5422cce2 ++
      wordBlock 18 15 0x235cb13c4198aa732a9d0a08d1028801240e2c0d8b2369ce20626019920a2604549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m1332.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨51,
      wordBlock 18 60 0x6668227008e90259d109c0433011526121e86e721cd287552227088bda2da592d2e901ea5462a01da81daa11ba91c2ada5b00aec4c9b3328158d0a14029100a54e1b8c8ab4642e692b864b639368a90ceab152ad9504b1812e604bd813a40963425ad1230848d21254c499a84b1a12f68b0b64a1ba41da9440a9102a500b11029528b04ae4ce2 ++
      wordBlock 18 14 0x8768819aa8b590235411586c4e10630824401130448408738a4a13a90b41850⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m1332.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨52,
      wordBlock 18 60 0x9364813940666823740967428981122049738485a122e84a621b5c889c22a238ad862c9d92a264b4ba40ba912ba51629d12a74aa9d94a76b2a01da817aa076a91c2ac64b00aec033b11c014880a440426086d324b6393096ad95b1180134404d9025ad1256c49921266a122684a0222808aa264280a9402a508a417ac12bb14a22c159288e9508 ++
      wordBlock 18 7 0x21c8d0650c248d0a20045411240e2c8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m1332.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨53,
      wordBlock 18 60 0x8738a2240a738814a80616023740a16045498734a1d54889c22b59928ce4ac9932b64ccaa51629cd2a7652a05ea81daa470ab696c470b1324158d10b9a1b4c86e322d9592d8e90ceab656c46004b9813840952425850963425ad1254c49821264a1226848da128088a022cad90a024a1ba51029c64a9102a4c9b110222a0a41bac46890a824a23 ++
      wordBlock 18 5 0x21da20662823948b5501982⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m1332.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨54,
      wordBlock 18 60 0xb13c61cca06608248d8aa062c8d909029460a9036a48d056b4199a113a64ac9a407a9d12a8076a035a82d6a11bab192aca5b00aec033b03dac4c90522029108682e426092a864ca5a433a948804bd8138404e9024e909614498212648499a848da128084a8212b088a022cad90a029440a7192a440a91a2c44088ac242b0a41bac12bb11a22c15 ++
      wordBlock 18 2 0x8e7048a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m1332.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1332 : BetaIrreducible3Modes.m1332.Ranked models[3]! BetaPrefixes.p331 3 33 :=
  (((((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows12
