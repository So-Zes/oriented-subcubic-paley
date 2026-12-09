module

public import Draft.Core.GateRowsData.Suffix311111
public import Draft.Core.GateRowsData.Suffix31112
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible24Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible24Rows22

def input0 : Chunk := ⟨348,
      wordBlock 18 60 0x2e408bba22ee90d481358d8d6d135bc4d7923664cda193686cdba337650e01d39234e4cd39e48e91a3a86cea8c4d8c536364e10139024f0a53da2540cd5244549d15636559d156d15606d59135664d5d9458911681b5a10168455a4096c2a5b0b56c64cc0bb30a9cca033481cd2a73712d40cf511bd4a035286d5a275712d82b7611ad9417611d ++
      wordBlock 18 60 0xcc1d7501ed521b65032dbc4bda52f6b4d6d639a34e6cd3a40ced953b694edaa3b6b0edad4c0a530364de4938454e649527055e51599258915626459b3567925a0673029cc0db30f6cc8db3305cd41736f1ce2075480d52135503d59d3568ed5b5b5a89d6a33602dd89936303d92336688da40f6a892d0b4b4812d414b5ad2d8c4b6362dc48b792 ++
      wordBlock 18 7 0x1379554e8ce5ab4c9953675560796260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible24Modes.m3244.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨349,
      wordBlock 18 60 0x39234e4cd39400e9023a468ea1b3ac69302e4cd9936314d9d9374e4e11939024f0b53d64541cd5274559c9567455b455c6458075624459b29674c5a07568435a409695b5b0b16c2d5b19330a9ccd933481cd2a73712cdc5b5073d456f5244d4a1b5300d52075716d82b7611ad85736244d923766cadad30b429358c4ea1c4e10958435a10b3366 ++
      wordBlock 18 57 0xda8ed910cba8e390ad6243cc0d754442d214b68e2dbc4bc2c2f0b4da8939a24e68d3aa24eb4b3b0b530764e9993b665456d5243561195a1c56d315d6358d916b4bcc0db3285cd2173676ce207511ed59cb56f2d5c43574cd6d936500dad2cb4812d400b6312d8d8b7122dc58b902340ccd634358d8d71235c58da193686cda1c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible24Modes.m3244.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix311111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨0,
      wordBlock 18 60 0x8b5924273250b8971225e489a1e26c6ca505296b4aa1c316b4c63131e49195b465791c2a471912635499d9281d4b1912d64518c5474e5256e128684bda1c2a88bd62a1c8aa262ac9908ce4a8992b264c2b932b49a64299d8aa632a990c676472b526894b2b5468951a394cad86c6e1d12874562b1b25b58cb4b45b592da586d722da592d2e4daa ++
      wordBlock 18 17 0x9ba34a57a4cd5252b8a4cd31a24c6f1474491daa4a47549135264d4d128499a13668a9922b64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible24Modes.m1786.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨1,
      wordBlock 18 60 0x8ad92427326e90aba4316b4c712498d92d64518d9467052101495b8734a22f6908ce4a88932b64cd226990a6762a98caa64319c0c676472a11cad4a2014688532a21b1e8744a23008ac6243009344896d626d70c488312a0c4c831b28cb4b45b591716466411d944b69546f2889822da592d2c95a825c589a1c316a12c65870b21cac88bc242f0 ++
      wordBlock 18 4 0x536409a6649a224d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible24Modes.m1786.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨3,
      wordBlock 18 60 0x5364a2b648ae924b4925c48979226c789ba4298d4ab18498d9281d4b1812d64519c14749521021a1e870b61cd2888da2a898b2b642f292a264ac9930b49440259d8a6762a9811cad49a254689532b61b1886c7a1d108744a4d1225b589b5c29bc4ab5931320c74a45b591910476b126f14a46146f2536aa1b5c8765097162a86622f090bc0c672 ++
      wordBlock 18 12 0x31c422ac826980a48d29334ab6431a24c6f132d251daa51b214910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible24Modes.m1786.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨7,
      wordBlock 18 60 0x26999268d9344c9ba4296b4aba4316b4c71232c6d195b499d5295b51d25495b8734a22f68aa262cad932ac944026990a6752a980aa64319c0c676472a11cad51a254cab86c7a1d108ac62430025b58ab5931220c4a831320c6ca31bc8cb4b45b591716463411918466412da5876b2227088d822b598b6964b4b256a097164a5612c6590bc24a8b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible24Modes.m1786.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨8,
      wordBlock 18 60 0x8b690971025e489b1b29400a635298d8ab1846569263549d25281d4a56d463651d261a1e870b61cad8734a2235888da22f6908da4a8992b264c2d932a24cd2462011ca849a254688532ae1b1892c6c94a825b589b5c2ad64c54831b28c74a32a2ccb4b45b591910473511d94476b1291886d721dac88d822b598ae864b4b2a86519584a5624a8b ++
      wordBlock 18 15 0x126cc475822a889344094ae29334a5482ad80ab6431bc51daa4b6921daa8ad922ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible24Modes.m1786.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨10,
      wordBlock 18 60 0x296b4aa1c2ac60aba3316acc5ad31e49195b4719126364a0752c644b581474984a021a1b8687a1c2a872a22235888da2a1c8aa26423392a224a89930ae4ca8932aca6762a98caa64319d9268951a2146895220e1b1886c6e1d108744a1d1588c024d12252a09b5c31520ca8b4644129184b6961b5c88d822da592d2c9a1c2ac6519584a5614632 ++
      wordBlock 18 18 0x86d824d9331c451d60934411daa84d9a1b5e8ad922dad92d264dab250b8971025c48979229400a505⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible24Modes.m1786.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨14,
      wordBlock 18 60 0xa70aa9daaab2b6adadb16aeccadb36491676465792c64518c5474e5256d99926664daa896ae8dca89a446e9d15a81daa11ba9326a4cda9416c4c9b13351cad51a25468e532b598d6683d9c0f5703d9cac9a7592ad64b152d16d64b6954daa640b9a01d680d5a11d6a865c02b700cdcb4ba40ba90aea8076a035ab696c033470b190aea8476c073 ++
      wordBlock 18 10 0x640a91912474491daa4a4754d125364999126a871ab64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible24Modes.m1786.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨15,
      wordBlock 18 60 0x5246999126ad92902ca923526364b5919ba46a991aba06ae91c1ad72101c990a744aa4c8b34491ca84a2012cad51a214ca86634998d6683d9c0f272341c8d2a856ea15eb152d16d645c5918d04765129184b69546f264079902e64579a918700cdcb4ba52a295a8a7652ada5b00aec033b12a2c5a8470b12c6566641a075a447ac073b13211cac ++
      wordBlock 18 4 0x534414d90a85714910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible24Modes.m1786.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨16,
      wordBlock 18 60 0x51d254c2d6ae91c99072a269c64a73569d10a9336c075b1326c4cd472a1468851a25468e522014cad66359a0f1703d5c0f672b26915ba9522a549b056ec549b152d16d64644119904765126f14a4612da564079902e66441a9186a561aa196ac66901ea40ba90aea52a295a8a7652a01da80d6ada5b02ad26314a5612c65642b9c0aba83d6c548 ++
      wordBlock 18 5 0x29c60476a1c035470b54748⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible24Modes.m1786.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨17,
      wordBlock 18 60 0x4b1812d64519c14749530b599926a981aba472101c99272a269cd2a73569d10a847aa4c8ab182c072b01dac4c9b34491cad49a254689532b598d2683c5c0f572341cac972b2a915ca7592a159ab586c54945b591716464411918476b126f14a4614daa64079902e66461a01d680d5a9186a865ab596ad869dacb36a990aea7352a0f5b132198d0 ++
      wordBlock 18 12 0x6ab212da452441a01e6ad91c9107256a9daaa9236acad498d9281d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible24Modes.m1786.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨18,
      wordBlock 18 60 0x470b52c604b585481b642ad91ab66649999372649c993a73429cd2a9402c072462011ca849a25288051a254ca8643d998d6683d9c8d072b22915ba9522a549ab586c549b152d16d645c5929184b69546f2536a9991066461995868075a03568475a9186a561c03372d2e94a8a8076a035ab696c02bb00cec1abb12212958518c94672b132198d0 ++
      wordBlock 18 5 0x1aa88532a5291da76a91c2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible24Modes.m1786.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨19,
      wordBlock 18 60 0xab69126364b191474e5206d90ab66649aa646ae91c843a446e9cd2a7442a501b01dac4c9b1402ccd2472a126894a201468851a2548805220d4ca866349a0f16ab25c8d272b26915ca9522a549ab582ad61b1526c54b464411dac4a461901e640b9915e664419918665619b5c6a461ab196ad65c033a40ba9c2ca76b2c033b02ad19584a561c073 ++
      wordBlock 18 13 0x2a01c49a22a15c463491daa4b691902b6ad81ab6472442902ca46b29daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible24Modes.m1786.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨20,
      wordBlock 18 60 0x5206d4c2d642b19a646a201aa646ae91c075702b5c99072649ca88a446e9440a744a9d15a846ea505ab192c11bb13251ca8472b528804b2b54688532b598d26ab25cac9a45729d64a8566ad64b15251990476b126f14b69546f268075a11d6ad65ab61700adc033a52a295a8a7652a01dab696c033b1222c4a8b16a2cdaa4b1954632666411cac ++
      wordBlock 18 11 0x118d2464491d1266449ab6472d26a48db00d51c2a4b0b54749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible24Modes.m1786.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨21,
      wordBlock 18 60 0x669919ba4686b5aa646ae91c1ad726429cd0a734a9d12a846ea11ea9406c076b34491ca8472b526894a2012cad51a2590f66634998d6683d9c0f272341cac8a456ea549ab582c15bb1526c54b45b591716463411910464611d94476b129184b69546ca6646199586a561ab19a56a2ada5b16a129584b1959990681d5c0ab72a2eac65b1322c548 ++
      wordBlock 18 8 0x476411da85240d99127244d2d6151d214749⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible24Modes.m1786.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨22,
      wordBlock 18 60 0x4b591474851d254c2d66649c992a446e9cd2a73569d10a9336c4c9b14011ca8472b526894a201468851a25468e532a14cad6634998d6683c5c8d272b26915ca9526ad60ab586c15bb152d1910473511d944a46146ca64079902e664419918665619b5c68075a9186a865ab1972d2e901ea40ba90aea76b2a01db36a92958642b9ca8ba7352c548 ++
      wordBlock 18 6 0x6ab312da46ad91c910a9235281d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible24Modes.m1786.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨23,
      wordBlock 18 60 0x4b591467051d25481b52101484266649999366e91aa606ae8daba4706b5c8427264e9cd2a7442a4c8a9402a505b01dac11bb1102c4c9b344990f6683d9aac9703c9cac9a45729d64a952516d645c5918d0464411cd4476511dac49bc529184b69546f2536a99910664619b5c68075a03568475a918700ce9daca8076a035518ca9cd4b132198d0 ++
      wordBlock 18 18 0x51e46cd10a85711d12476a949136686dab6472441c9137286dcb49a76aaac2dab6b6cdad499c12c60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible24Modes.m1786.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨24,
      wordBlock 18 60 0x51d21474951d39481b642ad99926a991c84372201c993a446e9d10a7456a11ba9406ac64b34491ca849a25288051a2146895220e915ba45729d64ab582ad61b1526c54b4644129184b695901e640b9991066461995868075a11d6a461ab196ad65ab61700cdcb4ba40ba94a8a70b2a01dab696c0abb06aec488b36a91958470b12958518c9c0ab ++
      wordBlock 18 14 0x640aacd10466491d12476a94d125364999126a871ab64724429c2aa76a92d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible24Modes.m1786.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨25,
      wordBlock 18 60 0x5206d495a5256d999266e91a1ad6a981aa646ae91c1ad7210dc99072a229cd2a81ceac64b01dac4c9472a11cad4a2014688532a14cad66349a0f16ab25c8d272b25cacaa456e915ca857aa549ab586c549b152d19904b695901e64579ab59700ce901ea40ba94a8a56a29caca7652ada5b00aec033b1222c5a8470b12c65681d5c073a81d6ac65 ++
      wordBlock 18 11 0x29d62a857118d2473491daa6ad92902ba92352d6451d25474e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible24Modes.m1786.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨26,
      wordBlock 18 60 0x4a065281b4b1914631530b599926a981aa646ae91c9907264dca89a51029d15a9102a4cda9416ac64b01d6c4c9b13351880472a11cad49a25468851a254ca866359a0f1683d9aac9703d5c0f672b2516d6476512da564079a01d700ce901ea40ba94a8a56a29d94a8076ada5b00aec033b06aec488b12a2c5a84b1954632642baa075472b1a0f5 ++
      wordBlock 18 6 0x49a3519125244ec42b460791c2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible24Modes.m1786.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨27,
      wordBlock 18 60 0x4607926364b59146315256daa606aa25ca89a734a9d10a81daa4c8a9336a500ab182c072b01dac4c9b1336c500b34491cad49a25468951a394cad6634998d6683c5a0f66ab25c0f572341cac9a456e9d64b152d16d645c5919104a461901e640b9991866871a01d680d5a918700adc03372d2e902ea8076a035b00cd4672642ba911ea83d6c073 ++
      wordBlock 18 8 0x6ab211d12664499b5b6a871ab6472d6ea48d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible24Modes.m1786.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨42,
      wordBlock 18 60 0x96b4295b1132445ad12648499384a1a12f68687a1c2a88bd622f68a86e2a1c8aa262ac98b2b6423390bda4a8992b264cada446e9c64a73569d12a81daa4cdab192c076b03dac4c9b3448142c050b8181b088d422360a064281d108c84233110b61d12874562b1ba456ea15eab592c54b8b6964b4b936aa902ea42baada5b00cea0f5a8476c073 ++
      wordBlock 18 16 0x52b822641244e126684d9a4d92a70aa9daab1234136606358195e06648199308d9024cd⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible24Modes.m1786.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨43,
      wordBlock 18 60 0x84d9a13a004d9813a4056b4236409320295b116b448d21264222f68a8724233932b69cd2a744aa11ea9322ac64050b8181b0607822360a06c423384c1a1d1090c024d12a456ea15eab592c54b052a01918089804270112221d948898223a08b1962da5909c24b4ba52a295a8a72b29d94ab696c033b12201990113221c2c90bc2911eab196c073 ++
      wordBlock 18 2 0x124421266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible24Modes.m1786.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨44,
      wordBlock 18 60 0x84982136084e822da492d2418d608e9044c91133445ad88bda42f692a26ac64b01d6c4cd050b822360a064281d108da130086c6e2b188ac6e4300a456ea548a9526c15bb152414a80644022600a46042701122044a8876b22260889c223608b1962da592d2e901ea40ba90aea52a295a8a7652ada5b02aec48806640454892a2ea075a83d62b19 ++
      wordBlock 18 2 0x52b84913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible24Modes.m1786.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨45,
      wordBlock 18 60 0x8e9024cd0952444c9116a449928687a1cad88bd222f68aa2642f292a264cada51029cd0a734a9d12a81daa11ea9102a4c8a9326c4cdb3448142e060782235088d8281d110b6130084c1a1d1088c022b18a45729d64ab592c549064401918089802270109c21b5c876522260889c22ba1909c2901ea40ba90aea76529daca8076cdaa90bc2c4c8 ++
      wordBlock 18 14 0x4980248d11224448d124421daa8b6924b499364a9daaa9236c489b12a41992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible24Modes.m1786.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨46,
      wordBlock 18 60 0x1264a12808686e1c2a870b622f68aa2642f292a269440a734aa076a83daa4c8a9402a501a9416c072b3348142d0606c2235090b4281b0a0744232108cc442d84c1a1b1b874422b188ac6e4b1ba456ea548ab586c549b152c14a80898022700a460427011222226088d822b618b6964270a52a2ada5b00cc18d00656042f01132222f092a2ea11d ++
      wordBlock 18 11 0x24880922444a98499a1360a76a81360066481993095244549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible24Modes.m1786.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨47,
      wordBlock 18 60 0x113244549116a61a1e8734a22f48a87242f292a264ac9930ae4cd2a41da911ba71929cd2a7442a076a8466a500ab192c076b1326c500b3348142e0606c181e088d8281b108cc4236110ac481b84c021b1888c022b188ac6e4b1ba456ea15ea9522ad60ab592c54b052a04488876521dac8ad662b618ae8694a8b00cecdaa065624a8bb01ce2b19 ++
      wordBlock 18 16 0x899024888499a13668a9922ba492d26902ba76a8136004d98199208d90236608e902549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible24Modes.m1786.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨48,
      wordBlock 18 60 0x936ae90acb00d413a406348199208d9024c91152445a9116b44990126484993870aa423390a0242f2930b64cada734aa0f1ab192c4c9b3448142d088d4242d0a06c281d110ac442d86c6e1d128ac6ead61052a02260109c04488112a21b5c876b2226088e822c658b6964270a52a295a8a72b29d94a80d6ada5b00aec033b06aec488a81d6a11d ++
      wordBlock 18 8 0x9344c12600644a126084e822d648b6924b49⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible24Modes.m1786.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨49,
      wordBlock 18 60 0x8b6929dada9216a48d04e9018d20656c22f60952425ad1152445ad12348495b1264222f68aa262cad90bca4a8992b2a4caba43da9cd2a744aa0f6a9402ac64b01d6c0f6b334a1b1e8ac622b1ba456ea548ab586c15bb152414a80644022600a4604270112221d94889c223608b1962da592d2e94a8a56a2ada50656044c81152045a892a2e911e ++
      wordBlock 18 12 0xb344c12660899024450921424890923449031244e126684d8213a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible24Modes.m1786.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31112.fits)
  all_goals decide +kernel

theorem span3244 : BetaIrreducible24Modes.m3244.Ranked models[3]! BetaPrefixes.p331 134 136 :=
  ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1))

theorem span1786 : BetaIrreducible24Modes.m1786.Ranked models[3]! BetaPrefixes.p331 0 28 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible24Rows22
