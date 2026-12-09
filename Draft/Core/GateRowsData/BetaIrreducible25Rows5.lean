module

public import Draft.Core.GateRowsData.Suffix211111
public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible25Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible25Rows5

def input0 : Chunk := ⟨15,
      wordBlock 18 60 0x59b29674a59d31681a5a10969025a469695a5b0756c2d5b1116c645b5716d646c0b9b0666c1d9b0a96c6a9b8466e205b9026e649b9aa6e999bb616ee85bba2740cdd0747610dd8817664dda8176a25dba478075ea447a991ea8c7ae92b02eac19ab0f6ad2a6b501af40abd12af68ad033b444ed11bb5112d4c9b540edd94b9116e48db9336ec44 ++
      wordBlock 18 57 0x1b161b869537a26e2a5da1b768cdda7376c0ddb4b76d65db5b76e4de19578695e8457aa12b0d6ad19ab506ad6a6d01bb51d2d489b9076e51db96b6ec62bb236ecadbb336ecd5bb692eda5bb6b2edad4d8b936364d91936664d9d937494dd8539024f1893d624f6a95631559d156d155d2558335610d59035644d5c64575915d94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible25Modes.m1003.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨17,
      wordBlock 18 60 0x14e9054811552458d11640c595b1664c624418e9064851923464cd1953068ca1a34869021a64a32468c99a32868eb263b618f2a63cd28f68a523394912527494a125a1b96a265ac996bc66a8c9ab2a6b4c9ad726c2d9b2b66ccaac19ab0f6ad11ab481ad2a6bc62af40abd12af68ad073b444ed11bb5112d481b7346dcd4b8076e445b9416ecca ++
      wordBlock 18 45 0x2d08b18e963ba294a0e5a1996a325b5996d6e5b6396e525d649a9926ba49b3566d959b6926da5ac33ab4ceb80b6e08db832ae1adb9076e42db9332e51dbb18aec65bb336ed15bb476edac0c91832660cbd833a20d52435a90e34839020e6a8527414bd05394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible25Modes.m1003.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨21,
      wordBlock 18 60 0x6c199b0766c6a9b9926e999bb616ee89d033741d1d8437620dd9137664dda6476a05da8978075e08d786b5e8427a215e9927a911ea8c7ad31eb5c7ae92b02eac19ab446ad2a6b4c9ad406bc62af40abd12af68ad033b444ed444b5326d4f1b7652e01db9116e48dbb34b3302cda073761d4c0f5681d5b4756f1d8077608dd8a13635cd9b2b6712 ++
      wordBlock 18 47 0x1b8a9769cddb4b76d6ddb637a656b5a9b51d2dda4b9076e51dbb0b6ec62bb196eccdbb356ed1dbb696edacbb6b7322eccbdb3362cd8bb3636cdabb36cecdb4b36d6cdbcb3711cdc5b374ecdd9b5159d458f5234d4a0f52f4d4c4f5363d58c7614cd8c17631ad9b49b02e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible25Modes.m1003.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨22,
      wordBlock 18 60 0x1640c59131656c59931891063a41921464cd1953065ad1a32868d21a46869928c8ba32468c99a32868cbda3a898f0aa3ca98f34a3da2949d252f49686e5a3396a265ac9973525d94989126a1c9aa326aca9ab326c1d9b0b66cca9b34b302ecc91b3266cca1b3681cdc4b3749cdd875113d456f5244d49d35689d5c475749d8077608dd82b76712 ++
      wordBlock 18 43 0x360650e11838d6194165a19976926a849ae926c1c9b1926ccd9b3566da29b6973161cc59b3636cd99b3676cdabb36f6cdd9b5074d452f5674d8c17668c0c91833660ce8834c90d52435610d6a438d20e408527414d90539414e9054811552458d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible25Modes.m1003.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨24,
      wordBlock 18 60 0x35c44d79135e50da1b368ccdb1336c6cdb9436e90e41d390b4e48539234e6ca39e48ea1c3ad30eba44d8b936364d91936764dd8539024f1893da2559d158435640d5913575915d9459b29681a5a1096c1d5b0b56d5c5b59330a9cc2bb3246cc99b3286ccd9b3689cdc4b5113d446f515bd49135284d4c0f5681d823760add84776302d8d73668d ++
      wordBlock 18 43 0x360653ac0936d64e6a93cd25652d59935a11568ca5b0b16d4a5b6956dac5b6b73076cc58732aecda3b36d6cdbcb36f6d41d350f1d452f5163d4bd35363d853363052d204b4a92d404b5a92d8d8b7922dea8bb612ee84bba235204d50335b44d6f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible25Modes.m1003.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix211111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨0,
      wordBlock 18 50 0x31ea91d5c536aa1b5c8abc4968e26d30a71529e54cba245b39174c49b452d155318d4d6386a3a1ace8b3462d959298e4b63936889636290a4a50532c6d16764b0b5481a5210e123484a1a2cad9286c9a1c298c4aa19318c91c2c498c54632530aa1a1c870b22a19930a8cba345d3a2cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible25Modes.m1246.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨1,
      wordBlock 18 54 0x29321491a53448a5a531b28c6f232d2d1d5c4a4614833848ba1d948b696423392b2a4c2b253209b4c29e40a79531680cb6332e8116ce45d3129104a6412d955358e1ac886b3a2cd08b656426090e824a6392d8c963629400a5a8461011c644a101481b5210a128490a024cd226870c5a84b1961a1c88bc1174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible25Modes.m1246.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨3,
      wordBlock 18 58 0x52409491226d70a41d290d4c7aa46442122e8687a1b5c876521dac888d62a318abc62b618b0764daa25320968e25b389b4c31e88cba245b39174c49e4528d04a4414762531821a8e86b2222d0909824da2254009636290a4c500459d9184049d25284052109495a84a1a2a8993348aa19498c61cd488bc242f029e454c625358a2cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible25Modes.m1246.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨7,
      wordBlock 18 60 0x31bc926754b5854748521c9494b84ab212d6873421d948ad862da5932ae4cca2552096ce29e54c5a032d8d16ce4652128d04a44129904b6554d6386b221ace8723222d08b656426090d824b63254009ba429400a501296a0a5ad32c6d1676461011c6449d25284052109495b84a1212f688a022a898b2b64280933489716316a1195888bc24a8b ++
      wordBlock 18 3 0x9b1e29464c6ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible25Modes.m1246.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨8,
      wordBlock 18 52 0x4a64548d25264a122e84b5a1a1e8a8c62c1d90bca4cab936a894882552096ce26d30a71032d8ccba245b39194849e452910535821a8e90d824b63935889500258d89ba4290a4a50131400cb1b458d91d645256a128084bd24280298c4ab192ae851958498c5295851d2a1cd429c454d6286b322cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible25Modes.m1246.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨10,
      wordBlock 18 60 0x4599a124686990a51d498d527614b585462a51d21482a520ce121c8487a122e86d721c1c888d62b618b074948826d30a71029e54ab1132e89174c4652129104b6554c635358d4da286d322d9590d824da2258d8a42d29404c50031e48cb1b459d91c644b0b5481b5210e123484a022a8990a024a1b26870ab19318c91c2c4a5624a8b32e8d174e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible25Modes.m1246.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨14,
      wordBlock 18 54 0xb118d1c4466119a881a9236a4a9a92b6acadb140ecd024607928194b695462a640799a1c66d71aa19726adca7372d2e901ea93d6ada545b3926d1536899a8e66d31a1956a655cba2a433aacd1b318d1636459d92c2d520694843641d99a646aa25c843a9326a505b046d2631518c94c2aa8476c07345d39cba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible25Modes.m1246.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨15,
      wordBlock 18 51 0x1ca1b66d71a1a5700cdc888726a2a4f0ab696c5a8b3329174c4a3412d95519894c606a441a995a522294ceab342ad10ab656c063458d91d644a101481b521099076661019ba4682b5a1ad6a2029440a5402a445b1102ccd2470b14672681d5c073a447aa07545d399a8c6a641ca63a5322cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible25Modes.m1246.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨16,
      wordBlock 18 60 0xa50b94913669d1c913a51c1162e476511dac5252d901e646b19b946ad65cb4ba407a9518a72b29d94a76b2a475b16a116ce45d2126d149c452d95535814d636a655cba0a533aa0d5ab442ad11b118116364719127494a1012c2d521014958661019a64682b5c8407220dc990a7192a445a9326a4cda9406c440498c52c6566641a075702ad9a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible25Modes.m1246.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨17,
      wordBlock 18 60 0xa9236acad476b12c1d536a99b5c66e51a01d680d5c1aa721c9c9aaa7442ac60b01cac4f045d311d4c49b4527914a441466251d899a8e6a441ab9172981ca62a533aa0d5b31811636461011d6449d2528404b0b5484052569907666e91a8406aa25c8427264a9440a5402a4c9a9402c440b1402ccd2498c5474a642b9aba1a447a9cd4b1322cc62 ++
      wordBlock 18 1 0x294f0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible25Modes.m1246.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨18,
      wordBlock 18 51 0x2cd0249d85281d68695ab5972d2ea035a93c2a51dab696c1ab45b39174849c4528d04a4412d1551989a9106a655ca607298a9488a533aacd0ab446cc60459d928404b0b5481b52101907666101a1ad6a101aa8972109c9927264e9500a91011958518c94c2a706adca8ba447aa11d5318a94c8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible25Modes.m1246.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨19,
      wordBlock 18 60 0x5234aa5a9b1461162e4607926f14b5812d6151bc9901e6457991ac668719b5c66e51ab59726a9cb4ba407a902ea83c6a119a93c6a51949b4527114a4414d606a441a9916ae45cba2a522294cca7332acd1ab442cc63b3689167649d254843525699076662019a646a201aa897210e9500a7192a501b046d1c2c51d29aba1702adca8bb01cdca63 ++
      wordBlock 18 1 0x11846⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible25Modes.m1246.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨20,
      wordBlock 18 58 0x5198148d2a41d2cd0251b294833642b199a866d72a470a91d6c1abb12a2c5a8b33291d4c49b4527914b655a9956ae45c1a372981cba2a522294cca8456acd1b318118404759127494a1012c2d52069481b521019880669919ba4682b5a1ad72101c9927264e9440a7192a440a9326a505b046d4632530a999906ae85c1ab535899a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible25Modes.m1246.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨21,
      wordBlock 18 52 0x476511dac646b1ab59701caa4f0b16a116ce45d2127114a3412d95519894d636a655ca6072989cba0a522294ceab342ad10b318116764719127494a1014842525619076662019ba4686b5a8806aa25c840726429440a7192a440a9406c11bb33492c65519c9c0aba447aa07566a31a990a5322cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible25Modes.m1246.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨22,
      wordBlock 18 60 0x476511dac4b07546ca51bc991ac664619b5c66e51a035706a9cb4ba407aa01da8466a4f5b03cac4a8b36a916ce4753126d149e45291051d894d6064239988866a39a9106a645ab9172d8dcba2a433a9488a533294ceab442cda2458d927494b0b5495a662019ba46a201c8837264a9500a9406c11bb14011958498c5474a642b9aba15358aacd5 ++
      wordBlock 18 3 0x146d2523491910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible25Modes.m1246.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨23,
      wordBlock 18 53 0x12635664619b94726ae9d10a91c2a51dab182c1ab45d311d4c49b4527914b455466251d899b4c68655a9106a645a9956ae45c1a372981ca6272e8a94ceb318118404759127494a1012c2d520694840641d99ba4686b5a84072109c992a5402a4c8a9416c11bb11014632530a9c1aba447aa11da5322cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible25Modes.m1246.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨24,
      wordBlock 18 57 0x2c4634611a9444a90b6a5ad4607926354b075462a668719b5c6ad85c9aaa407a902ea7442a01da80d6a51dab696cdaa49c4529104b4559a8866d31a9106a655cba2a5222ad11b018ecc63b36891636475912749520694843525619076662019a646a201aa897220e9500a7192a505b046d4632530a9ca8ba8475174e7298ead15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible25Modes.m1246.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨25,
      wordBlock 18 57 0x1c9aa72d2e901ea83c6a465a91c2ada5b00aec0f2b1222c5a8b36a926d149e452d9551d899b4c6a655ab9172e8a9488a5332acd1ab656c063b1182cc63b36891636461011d6449d2528405206d4843525699076662019a6466e91a0ad686b5a88072101c990a5102a445b11011c2c4b19599906ae85c073a81d6ac6545d399a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible25Modes.m1246.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨26,
      wordBlock 18 53 0x29074476511dac6407991ac66e51aba0a76529daca91d6a4f5a9476c1abb12a2cdaa45b3926d14b6554c6053689908e66a21a9957068dca60a433a94ceab346cda2458d918404719128404b0b5988066991c8407264a9440a7192a505b046ec440498c54632530a990ae66641a075706ad9a8c6a642ad15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible25Modes.m1246.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨27,
      wordBlock 18 52 0x531092c60520cd915e668719b5c68075a0356a865aa60700adc033721cdcb4ba7442a470b13c2ccca45d3126d14a44146625358d9a8e6a441ca62a533aa0d5ab442c063b318116364b0b548425256d98406a101aa89a54029c64a9326a500470b12631519c9c073a447aa0f545d39ca63a5322cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible25Modes.m1246.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨42,
      wordBlock 18 60 0x491048431240e4b5ba51129446a7112a481b110ecd1a0635824f1093d445ab126aa121e84b5a1b5c88bd62af18b6964232a42ba90d6a93c6ada5b00aec1abb36a8154e0a344299510e8a1a8e86b3a1b4c8b3464a6392d8e4ba39368a90cea8356acd1b018c13660933425ad848d22a898b0b62cad9286e9c64a9416c11bb344a2a19a84762cd5 ++
      wordBlock 18 1 0x24d63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible25Modes.m1246.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨43,
      wordBlock 18 50 0x122022c8d0a46048ca86d7290d6b03caccca0a654436386b3a2d9590e824a6392d8e94ceb318012f0096a025ad12348495b84a1212f088a022cad90a024a1b9334a9076a51029c64a9116a500b1102cd120664022f0116a21a1c870b222f0a447aa075b132014c80a340299010e821a8c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible25Modes.m1246.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨44,
      wordBlock 18 58 0x4e5013ac0a46049a8848ba1d948ad864270932ae902ea435a9d94a8076a119b02aec47005338194810d8e1a8886b3a1c8c8b65643a092d8e90cea5222acd1ab446c46004bd82549096b4495812642128484a1a4280a43da9440a7192a445a9326c11bb110015a8065601990115222a1992a2ea075a83d6ac650a64043a086a322cd5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible25Modes.m1246.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨45,
      wordBlock 18 60 0xa90744842b04682918109c048ca123ca1b5c876522ba1936aa901ea40ba90aea8076a460b03cac470b36a8154c0a354299110980436210e8a1a8e86b2222d08b34642609358a94cea7332a0d5ab442cc60b36882549096a448d012348495a848da128684bd22cada43da9440a910018d0113221cd488bc22a19a447aa0f5b132028d08b356cc62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible25Modes.m1246.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨46,
      wordBlock 18 59 0x2559096962b618b6964caba435aa01da80d6a460a93c2ada5b00cec0f2b06aecccab36a814ce0632019480a65443a386b221ace88b422d9592d8e4ba3a533aacd0ab446cc60b368813600952425ad12560495b12648499384a0212f08aa2642809334a9076a5102a50106340195808bc0295892a2e4c2aa447aa11d0552028d0a5322ad15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible25Modes.m1246.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1003 : BetaIrreducible25Modes.m1003.Ranked models[3]! BetaPrefixes.p33 7 12 :=
  (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4))))

theorem span1246 : BetaIrreducible25Modes.m1246.Ranked models[3]! BetaPrefixes.p331 0 25 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible25Rows5
