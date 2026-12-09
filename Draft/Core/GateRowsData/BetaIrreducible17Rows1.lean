module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible17Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible17Rows1

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x58075624459b29674959d2968425a409691a5a5696c2d5b191b02e6c1d9b1ad6d2a5b8406e109b9926ed85bba16f689d03375205d8407610dd8807620dd91376649d99376a25dd94782b5e8407a109ea647ad31eba4ac0bab076ac3dab440ad206b4a9ad326b500af192bcd2af68ad073b446ed440b5206dd94b8476e445b9236e4cdb9402e505 ++
      wordBlock 18 55 0x2e0ab6d116d11e4c0d936ce4f1953cd255b595a1b56d715cd45a86d6a1c5b0b1b0366f695d2467686ddb1b76d31db5b76d71dba178901e5ad7aa2deb497ad2deb5b7b6aab4adad416b712af696d01bb491ad712ba40eedaabb6b532664d8d936764ed853c2a4f0b53c624f1915274558d956d155d2558405644d5d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible17Modes.m3241.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x1656c59921664c624418d9064cd1952465ad19b2868d21a56a32368c99a32808cbda34a98ea263b618f34a3da2940ce523694a02528494bda548195b465a1b96a265ac9973525d9498a0266ca9a8726a8c9ad326cad9b34ab02eac1dab0f6ac99ab440ad2a6bc64af34ad033b41ced0f6b446ed244b49d2d481b7352e01db9102e505b9b2aec64 ++
      wordBlock 18 58 0xd4145ba1b407ae8430d4043ba11491856d6166405ba41a40c69181a46c6b4b1ae906daa8d21636f68ee863da594a1a5b5996d6e5b5c9759260ad9aa2e6b5b9b6aab6f1ae10abc65af696d01bb491ad6d6b610ee42dba102e842bb0b6ec65bb2b6ecd5bb6b032f60cd9835a90d6b438d20e40839921491052f414bd854c9155245913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible17Modes.m3241.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0x7620dd99377651e01d782b5e1ad79215e48d7a101e8427a201e91a7aa25ea8c7ad31eba4ac1dab0f6ad2a6b4c9ad402b501af192bcd2b40ced073b446ed501b5b46dcd2b744ae01db846ee11db9236e4cdb9402e505b9b2b30adcc99b3280cca1b3300ccd933366cd2073b61d446f515bd4a035284d520756d1d5c47601dd82b7615bd89136b4c ++
      wordBlock 18 60 0x76d6ddb5c7aa2deb4b7b191ed947b689eda47b695edaa7b6b2b6d2adbc6b6f2adc4abc65af696d246b5b5ad712b90b6e4c8b96b6e6d2ba40eec2dbb696edaabb6b73236cd21736f6d4c1b56d6d6a275b49d6d2f5b4cd6d675b5cd6d876505da40f6a8cdad2db0766d205b8406e109b9926ed85bba16f689d033741cdd07674911d8407610dd880 ++
      wordBlock 18 3 0x1b4856f695d81b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible17Modes.m3241.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0x1491052f41532456f116348591316648599317650624418e9064cd196b466ca1a56c6b4c8c8da32668ca0234a98ed863cd2940ce524494a02528494bd252f69686e5a899734a601d98a02648599b2a6a899aa326acccc0bb3286ccc033306ccd9b3712cdd273902d446f515bd49135300d5b475711d5d275903d644f60add8a03674ada40b691a ++
      wordBlock 18 60 0x14c1a3035daa2c35010dbc43ba10f3483da5154045b5c1940069031ad2c6cd21b6506d951b6886da51b6aa302d8d8da36f18ee863da594a1a563696a325b5b96d72602d982b66a8b9ae926da59b6ab3485cd4033501cd8db5306d52035500d58db56d6d5c5b595bd80b76505da40f695bdad2c32f60cd9833a40d32435ad0e40839920ed843da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible17Modes.m3241.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x35c44d7913640cda1b37650e42d39400e5ad39b28e9023a468ea1b3ac6ceb5c3ae91302e4c99937494e10139024ed853c2a4f1893c64540cd5274558d956d155d25581b5656d5d6457651624459b29674959d2968405a10969025b193302ecc2b73280cca1b3481cdc4b3b61d446f515bd49135481d5a275712d82b7611dd9217648dd9d2b6b4c ++
      wordBlock 18 53 0x33075d82acb6f12dbd8bc2d2f694d71636a24dba33aa24ec2d3b654eda53b6a8edac3b6b530764dbc5374a4e6493c655491953645664d62645a10d69585b6b73236cd2033676d4c1b5480d59db56d6d5c5b5b5cd92236500d94176903dad2cb4812d404b5ad2d8d8b9022ed84bba12ee90d48135400d636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible17Modes.m3241.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 60 0x29214a48d29334c81a32648c99344d9113665240d49135264e12468499a1366890a624c9256b49792306acc429318c4cb4b44579181a4656d1c2a4a56d2d6485b5a1cd5883d622348a8722da590bda4ac925a3896ce29b4516ce4b4552d955368a4a6392d8ca429290b4a50552069481b5210e1234848da1286268712631930a8cba345d3a2cd5 ++
      wordBlock 18 3 0x981a488d24429⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible17Modes.m3484.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 60 0x5240149105244a224026640aba4316b51716464411918498d9295b4b591463652d2e101e8734a22f68a86e402b912a244c891bca4b4b2522094c825b38974e26a309b4c29c58a9102a640ad9532d8d29104a6412d95509814b638532216ce909824b63931889500296a0c500459d9184047191481b5210e123688a009a1c316a21c2c88bc1174e ++
      wordBlock 18 3 0xa48d312012900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible17Modes.m3484.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 60 0x250b4a01d280d4aba4310a4c42d316a517164646122704b5914631518d947498407a10ae8734a201d880d644c892a264daa25320968e26d30cba145b39174a4a34129105098214c8909824c629358a4da2258d89ba429400a5a931400c792459d918404759127495210148425256a128684bd22c2d8b2b4aa19498c5474a8735222f090bc22cd5 ++
      wordBlock 18 15 0xc48526648c48d25234ad9452d864b6129214a48d2aa24c992464012900524094910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible17Modes.m3484.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 60 0x871922240266409dac2ae90ada5316b4ca8b4656d23604ad65474952d2e16d68734a22f68b19644c891bc894882532096ce26a30a9102a640ad9532d8d27114a44129904b655426050d814b638522214c885b3a2d95909824b6393188a50029404a5ad31400cb1b459d918405210148425256e128084a1212f688a022cad25c58c5a84656222f0 ++
      wordBlock 18 4 0x2aa24c480464014913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible17Modes.m3484.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨8,
      wordBlock 18 60 0x890a6248d8932624cd25e48aba4310a4c42d316a5102e45b591dac4807523604b591463151bc947498407a1c2d8734a1d9488bd222f690bda4ac9930b4948825520968e25b38a91032e84cda245b3927114a4412cd550d814b63852224360254009ba4290b4a50029404c50031e48cb1b458da12f42a8651958498c5295851d2a1cd45358a2cd5 ++
      wordBlock 18 10 0x910a644c9913349a8b2b650948029214a48d312011900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible17Modes.m3484.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨10,
      wordBlock 18 60 0x8499a248825e4899182a86cc4a8316b4ca8b46069181b480d52360499d9281b4b5912da5500ad407351d26101e870aa2234888da2a1b8ad662b618b696402b908da44a825220954825d38a9102b654cb6349c4529104b655436090d824a6325400a505296b4c50031c48ca1b459da1234848da128088a009a1c465614632870b24c2a32e8d174e ++
      wordBlock 18 11 0x22244889191d92489d2226685d38948029200a4882aa261246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible17Modes.m3484.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨14,
      wordBlock 18 60 0x64919a5ad72d6e9246a499a9276a5416a48db1c4916d6460691c2a4a56d2c64500ad4b4b64079915e666499a1c66d71a03568475aa646ae8dc033701d9ca89a42ba911ba7456a01da81daac6445b392cd54b4552d955298d4b63536899b4c6a64e96ce4b0b5481a5210da1ad7210dc9927264ea505b046d1c2c518c9c073b01cd174e72e8eacd5 ++
      wordBlock 18 8 0x6ad31227451b25ab5ca5c4ac429b12a6968e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible17Modes.m3484.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨15,
      wordBlock 18 60 0x4a87126d65286da5ad45b591a1c6457995a8668719b5c72d2e901ea5c5aa073a89c2c02bb1222c4a8b16a2c6f245b392d955298d4b6365221a91070981c3a0a5222ad954610128405206d484366101988066e91a8406a201c84272201c990a5402a445a9322a500b1102cd124b1954672681d6911ea81d6ac65b01cd174e53189a9907298ecc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible17Modes.m3484.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨16,
      wordBlock 18 60 0x518c54c2d6407999586a561ab596ad85c1ad716a1cb4ba52a296d6a6462a270b01d6c0abb12a2c4cdb16a116ce49c452cd54b6554b635319594886b655c26070e81cb63a522294cda5b3aa711aa442cc65458d918404a10148406610198806a101a8806aa25c8807264290f6a5402a445a9336a500b046ec440465612c65681d6a07566a31a990 ++
      wordBlock 18 7 0x146d151b25924064e82c91345b591c2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible17Modes.m3484.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨17,
      wordBlock 18 60 0x45b591716489c12918518c54749530b5911e664619b5c68075a035681d9aa196ad65aba4702b5ca89a407a9716a847aa260b09c2c67245b39174a46d3126d14a34129104b355a91072e86a6d1b09811840475912c2d521014842525699076661019ba46a101c84072109c992a51029500a9102a500b1402ccd2642b9aba1a447aa0f5531894d62 ++
      wordBlock 18 17 0x146d16ad3146c96656ac4a9b16a52d94a523549106ad25c9107256aa489a9236a4adb1c4ac910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible17Modes.m3484.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨18,
      wordBlock 18 60 0xa922116d645c591c2a470b52676646b599586664da03568981a9586ad65ab61a5c5aa0f6a89c2c1abb12a2c67245b3928d04a4412d95509814b63652219a8b6a4429488a9c46c2604610128404b0b5481b52101984066201a8406a201c84072109c8807264a9076a5402a440a9322a505b046ec440465614632530a9c0ab706ae911e72e8e94c8 ++
      wordBlock 18 4 0x695212a1b5286d9266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible17Modes.m3484.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨19,
      wordBlock 18 60 0xa9221102e49bc52c644b591402b51b29901e640b9915e665619992681d9a9586ad65aba472d2e902ea446e94a8a6462a076aa462ac64b02aec4a8b1326c6f249b4527114a4414a6352d8d948866a2dcba1a5222a6d1a9c46a910ab352cda2459d948435256990766aa25c8807264a9500a9402c500465611c2c4a561474a6ae85c0ab45d39ca63 ++
      wordBlock 18 15 0x1ab4c47349227451b26c5a945b292cd44b651954844991928068a01a4887256a9266⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible17Modes.m3484.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨20,
      wordBlock 18 60 0x64901c95aa4981195a470a91c2d4898126f1500ad46ca66d71a035716a2911ba52a295a8a744aa11ba89c2c075b06aec488b12a1174a46d3126d14b4552d95509814c65652219b4c70981c3a0a5222cc654719128404b0b548406610198806a101c84072201c992a5102a440a9416c11bb11012c65530a9a0756ae85c1aba81d59a8c6a642ad15 ++
      wordBlock 18 11 0x146d14734946c951bc5995aa646916ca46b312cd4a5b294903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible17Modes.m3484.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨21,
      wordBlock 18 60 0x45c59267651b2991ad66561ab596ad85c5a872d2e9716a89c2c4a8b16a2c67245b3928d04a4412d95509814b6365221a91070981cb63a5222a711ab656c260459d9184047191284052101495b641d9984066201a8406a201c84272201c990a41da9440a9116a4c8a9402c11bb1402cd12465612c65519c9c0aba447aa075531899a8c6a64294c8 ++
      wordBlock 18 5 0x126d66491993a0b244d16d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible17Modes.m3484.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨22,
      wordBlock 18 60 0xb244d102e45b591cd4480d52a194b591463151b2946f2666499b5c676519dac680d5a9586ae91c0ae72d2e902ea446e94a8a64629cd2a8076a918b02aec4a8b36a916ce45d291b4c49e4529104b3554360652219a8b66d31a91072d8e9488a533696cea9c4516364b0b598806a201c8837264a9500a9402a501b140119586ae85c0aba83d6acd5 ++
      wordBlock 18 13 0x146d16ad311d9251b26c429b16a52d946552149035244dc95aa9236c903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible17Modes.m3484.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨23,
      wordBlock 18 60 0x45b591716460691c2a470b51cd464479991866649999366d71a01d680d5a2706ad65c033a44769716a81daa11ba8982a270a8bc2c1abb19c916ce45d291b4c49b4528d04b4552d95509819b4c6a441a99370982a6d14759128404b0b5481b5210198406a101c84072109c993a41da9500a9102a505b046ec440b14014632706ae911ea5322ad15 ++
      wordBlock 18 11 0x146d16ad3146c951bc5995a4b35149135286dc9137256ac712⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible17Modes.m3484.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 18 60 0x5286da488725629266a9221181a468711c2a499d92c6464079902e64579995866871a01d680d5a9586a991ab596ad85aba3a407a902ea52a29c2ca80d6c0abb06aec4a8b30a929104b6554a6352d8d948866a2e9488a9c4516765206d484366201a8807210dc8807264e9076a54029c64a9406a505b046ec500b34491c2c530a9c1ab45d3aad15 ++
      wordBlock 18 5 0x1ab4c4a86d2a1c4a98d9548⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible17Modes.m3484.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨25,
      wordBlock 18 60 0xa9236c4454656926f151b29901e645799b5c6ae91c5a872d2e901ea52a295a8a81cea270a9bc6ada5b00aec488b12a2c5a8b36a926d14b6554a6352d8d948866d31c26070e829488a9b46cc65458d9184049d2528405206d48405256998406a101c84072201c990a41da9440a9102a445470b12c6566641a075ab196c07345d399a8c6a641ca63 ++
      wordBlock 18 9 0x11cd2488d12b5c51b25995a45b292cd468a01aa8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible17Modes.m3484.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨26,
      wordBlock 18 60 0x64901a5ad45b59181a470a91c2d4a865402b518c5901e656a199936ae8e911ba52a295a8a5b5a9d12a76529daca846ea270b01d6c1abb1222c4a845b3929904b3552d95509814c6565221c260a522296ce458d91c6452101984066991a8406a201aa8972101c8807264a9440a9102a4cda9416c11bb11012c65518c9a075706aea0756a641cba3 ++
      wordBlock 18 5 0x11da251b4546c9716b51260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible17Modes.m3484.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span3241 : BetaIrreducible17Modes.m3241.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))

theorem span3484 : BetaIrreducible17Modes.m3484.Ranked models[3]! BetaPrefixes.p331 0 19 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13))))).append ((((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18)))).append (((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23))))))


end Seven.GateBits.BetaIrreducible17Rows1
