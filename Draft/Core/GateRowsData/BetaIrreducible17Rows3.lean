module

public import Draft.Core.GateRowsData.Suffix31211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible17Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible17Rows3

def input0 : Chunk := ⟨121,
      wordBlock 18 60 0xd244c45a98686e1cd2876b2201d880d62a1b8ae862da5900ae4033918ca4ac9c5b5b1918c89c32918cad87402bd00cf4270d1bc816ce09e442d95109804ba31368a14c889b462cd48b6564ba39358b174ac9b472716ca44012f404e9025ad1256a12f4c4c031364c8c03411bd0c0018d008bc042f01132222f0c447b1716d1d2814c80a3421acc ++
      wordBlock 18 11 0x346d1840af2b5c92d8412660510015000a4004903880b72505⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible17Modes.m3484.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨122,
      wordBlock 18 60 0xc952015ad0b69445ad8407a102e86d722234888da2a1b8ad862da5908da44a8c52a31712c6463211bc8d9b2918ca5634073d18cb474e05d381b4c0a4402d9512d8c4ba31368a14888b6564a6392d8e4ba3c52232910095202549096b6123684a02228090a031280c4d9b2300d0c034712065602360115221a1c92a2f40ab10d83174ec9c474360 ++
      wordBlock 18 9 0x1da20765415000940445001364a1246c92032505⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible17Modes.m3484.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨123,
      wordBlock 18 60 0x11bca101e8734a223488bd223a08a86e2a1c8ae862c658b696402b900ce4cadc8d932366cad674033d02b744a8d1d24174e09e442d9512d8c4da28522226d18b3522d9590e824a6392d8f1488d0d9812f404d9813a004e9024c90952425a984a0212848b2b64280c4a031364c4d9b20adc8a034280056a01990116a21a1cd1d28299010e83174e ++
      wordBlock 18 11 0x1d92c656b2234ca56c4843c48d31636c9217495b0656822f4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible17Modes.m3484.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨124,
      wordBlock 18 60 0xd244f491ad246c44a811336101e85b5a203588e822da592a264cadc407b102ec5b5b2035c81d720f5c89832270c98c726f1d00af4033d02b744a8d18cb46890522026d10b6544ba31368a168e8b65643a092e8f1488c6a3012f604e8013a40933425a8848da128484a1a228090a024a1bc4a132280d0a0015a80664023a0116a3211d0a64043a0 ++
      wordBlock 18 8 0xc640b19030764b1913c646b191bca44f4903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible17Modes.m3484.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨125,
      wordBlock 18 60 0x1334b2485c92372500d244022f611336101e842ba1cd2888d222368a872402b900ce423692a264ac9932b71918c80d720f5c98c72918d00af4033d01cf4b4b0b354426012d8e168e85b3a42609298e4b63c9c5b2910d0d9812f604d921234848da1286c4c031306c4d932300d0c0018d008bc042f0113221c2c8a86710aec447814c80a343174e ++
      wordBlock 18 4 0x912a744a9054002500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible17Modes.m3484.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨140,
      wordBlock 18 60 0x48d932234cad7344a9d2a24a48529234c9034491949925264f1264c92372505d244c95ad25e48ada532d2d115e4606926764a56d2d644b695407351d3b102ec42b71712c80d720f5c846f402bd00cf4073d02b4968e25b38ad9549b452cd54b4554b63d0d9b4b63258d8a42929414ca1b459d948435256f1286c82b49a1cc4578cba345d3b168e ++
      wordBlock 18 4 0x48910ca89476a92274⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible17Modes.m3484.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨141,
      wordBlock 18 60 0xc9400aa1b2ae90ada5300ccc6364664126764b591474e52d2f2075d00af4073d02b742f0d122344a8d1bc8948825b389a8c2a440a9902b654cb6345b3928d04a44129904b65542605298f1488c6d332716d09834b6325400963626e90a5ad31400ca1b459d918404a101481b5210d495bc4a031366c8c03428025c589a1c316a3111ec4579174e ++
      wordBlock 18 2 0x336b724a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible17Modes.m3484.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨142,
      wordBlock 18 60 0x276b0a01d2b694c429318c4c63632a2d101e440b916d64656d2035509c14b4bc456f16d6c81d720f5d12a3468ed2a2f4b4b25520968e26a30a9102a640ad9532d8d16ce4a44129904b655436052d8f1488d09834b63258d8a50029404c5004610127494a10148405256f1300c4d8320adc8c032749d046c95a8298c4aa19465612631c42bb168e ++
      wordBlock 18 10 0x51b44cda5449111264449d31500c9403450025b589990⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible17Modes.m3484.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨143,
      wordBlock 18 60 0xd1400979228074aba4310a4cdaa440791cd4489812270499d92d64518c54749c5b5b20f5c89c340add09c34689d1a3b46f225320968e25b389acc26d30a91032e84cda245d2927914a4412cd550983174ac6d332716d0980963626e90a42d31400c792459d918404a101484052109495ac4c032300d0c034712298c4aa19c42bb111e531894d62 ++
      wordBlock 18 12 0x32a2744a9d2d24ad944b6514b61c52374b61523414992c92372500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible17Modes.m3484.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨144,
      wordBlock 18 60 0x26a2f2488c9417450025e489a1b28074a0352a86cada5312a0ca8b336a9195b470a91c2d480d5227048d8126764b6954b4bc5b5b22f0cad67402bd19cb4a8b2522094c82552096ce2b65516ce4a3412d154b655436052d8f1488ca443426029414a5ad3140116764610128405210148425256f1300c8a011958c447b1716d02aca71132e8f2711 ++
      wordBlock 18 2 0x276889daa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible17Modes.m3484.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨145,
      wordBlock 18 60 0x276a92274c8bd0ad944b6531266c54032480c92232500caa27450025e489918276b0aba4316a4c63632a2d102e48d812d6451b294b4bc446f14a8cac67402bd2a2f4b4b25220a91032d8ccba149e45291050d814a63c52231b4c296a4c5003286ccb1b459d94843c4a031364c8a009a1c2ae8519584a563115ed02aca79145d394d62c9c474360 ++
      wordBlock 18 1 0x9da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible17Modes.m3484.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨146,
      wordBlock 18 60 0xd1200971225e489990276b0aba4300cd181a4606d195a476b12075489c126f14ad852d64500ad403351d27111bc5c4b2035c81d7211bc89c3402bd00cf40add12a34749252209a8c26b309b4c2a640ad9545d2927914b4554260531971488c5d2b1b4cd0980a42d29414a5a93286d18404a101495ac4a0320add0a00aba1316a12c65c8474cba3 ++
      wordBlock 18 6 0x276889daa449d113645264f24a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible17Modes.m3484.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨147,
      wordBlock 18 60 0x523432500d12034711276509dac2ae90ada532a2d195b499d94b4bc5b5b2075d19cb46f2d2a2f4b4b2522094c82552096ce26a30a9102a640ad9545b3928d04a44129904b655436052d8f1488c5b3b4260d2d8ca50131400c712459d918404a10148405210949585256f1280c4c1b20adc8c032689d046f4712256a09716316a11958c4478a711 ++
      wordBlock 18 6 0x336b4cda52aa24adad464012900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible17Modes.m3484.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨148,
      wordBlock 18 60 0x25e489dac28074aba4310a4c63132a2d101e45b59195b480d523604b5914749c446f16d6c646320f5d02bb46f2d2a2c948825520968e25b389acc2a440cb6332e84cda245d291b4c49e452cd550d814b63c52231b4cca4409500258d8a42d31400cb1b458d9495ac4a0320adc8a034280298c4aa192ac651958498c5295851d2b40ab5358b168e ++
      wordBlock 18 7 0x146c92b650a48dc5403248dc94034500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible17Modes.m3484.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨149,
      wordBlock 18 60 0x25e489d94276b0a01d280d4ada5316a5181a489812270499d92d64500ad403351d27111dc6d73211bc8bc3402bd0bc347492532096ce26d30a9102b655174a49e4528d04a4412d154b6554260c5b3b1b4cc9b472716d09809ba429400c5003286ccb1b459d918404a1012c2d52109495ac4c032300d046f4300d1c489716530ab111ec5c58cba3 ++
      wordBlock 18 9 0x9da2276ab4b4952e8d4993c54032500d140095ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible17Modes.m3484.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨150,
      wordBlock 18 60 0xc94149792270b0a0352a86caa1c2ae8cada5312a0ca8b46069201d480d52360499d9281b4b1914b4bc52a31712c6463211bc857b402bd01cf4a8b2522095482a440ad9532d8d2d154b655436052d8f1488ca440963629404a505296b4c50031e4916765206d48435256f1280c4c031364c8a03411bd0a011958470b12958d02accba345d3b2711 ++
      wordBlock 18 6 0x276889daa489d0a488c499b2488⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible17Modes.m3484.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨151,
      wordBlock 18 60 0xc92172488c923724a825e4899902a870ab612b694c63631bc9101e466412075489c12b5952d2f102ec81d7215ec8d932b61d00af4033d01cf40add12a34749252209a8c26b30a9902b654cb6332e8526d149e4529904b65542605298f1488c9b474260258d8ca1b459d91c6449d2528405210f1280c4d9b20adc9d27428026870c5a8c4579174e ++
      wordBlock 18 11 0x9da22ad309daa2ad932234cad70a485292371266c52032480⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible17Modes.m3484.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨152,
      wordBlock 18 60 0xd1200979226640ada5318c5181a470a91c2d480752035481d52270500ad4270c407b102ec447716d6c5c4b2035c81d720f5c846f2270d00af4033d02b744a825220968e25b389a8c2a640ad9545b3942605368b1a8cd0980963629414ca1b32c6d16364610128405206d4840c4a131286c82b74280d1c48a6312a8652c65518cb211d32e8f168e ++
      wordBlock 18 7 0x991a32a251244449811264449d14993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible17Modes.m3484.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨153,
      wordBlock 18 60 0x2b357148d324411364c92372500270b0a0352a870c429318c4c636489c126764a56d2d64500af20f5c89c32364d00af4073d02b74689d1a3b46f2d2d2c94c825a3896ce2a440cb634b35542605298f1b4cc9c5b2910d09809500258d8a42931400ca1b459d918404a10148435256f1286c4d9b430025c589a1c298c4aa19c42bb111ec4579174e ++
      wordBlock 18 5 0x12b4c31a38ca89330b744a9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible17Modes.m3484.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨196,
      wordBlock 18 60 0x39214ea1b3ac6ceb4c4cd993c2d549d1563655b4559035891168435a409695b8c91a32668cd9a34a98f0b63cad8f68a524494a1a52f699216648d993366a1b9ad70b81a2e468d1ab4c5796035588d254a92dc48da1b36e8ce7924d8d93676571916c6496a266c2d2d0a4e5055610e32868f0aa52342e864d429398c9381a570b166328e8665c2c ++
      wordBlock 18 6 0x3a64953649b190b505358d8d993⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible17Modes.m3484.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨197,
      wordBlock 18 60 0x35c58e48539234e91a3a86ceb4c4c0b93246540cd5234559d95d945a409695b5ad3232468c99a33668f18a3cad94bc252f699216648d9a86cb01e2e468ba1c340acd5a839bc9315e4e469502b581d56234940ae66f22dc48da1b36870dba4396b4eba44d8d936724dd395d648c8da5a1c9b0b26cd24f1896842948d2528498a126a1c9aa325c2c ++
      wordBlock 18 16 0x2d234b4855a462348536a30ed954dc59536455d3969128db3a36d696e926c659b690b5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible17Modes.m3484.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨199,
      wordBlock 18 60 0x54d9163649b188d63639214e48d3a46932464f0b55636559d95d945a40a32468c99a3c2d8f18a3cad8f68a528694bc256d197652601d99216648d99b28b91a376b0e03539bc9301e576b16035950a654a9980d666f22dc58da1936e84dba4390b536364dd2557495b1896d649b0b66cad2d6a53c6259d29695a8ca1a52f42e864d5a98e86662f4 ++
      wordBlock 18 10 0x54c19691894918d02e540b8b99236b30e9924dc593912⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible17Modes.m3484.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨203,
      wordBlock 18 60 0x3a408ea8c3ac6d32464c99939024f1955244559d957115640d59135765166ca5a409691a8c91a32668ca023b618f18a3cad9491252f094bda624499216648d9aa2cb11e2e468d4a9376b0e6f24e4693b59576b23b59989d266f236c6cdba4396b4eba44d9d9374955d25595b5b19632f68f34a5a8b96a326cad9b348d7114f188bb19599ca5cac ++
      wordBlock 18 20 0x2ea24da8c3b6b537165a4496dad8d2265a6496d8e5c649b194b4812d6b4d4813640cd91337650e48539234e500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible17Modes.m3484.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨204,
      wordBlock 18 60 0x3644ce48539234e6ca3ac6ceb4c4f0b5563655e4559035644d5d945a562302e8f2b63da294a1a601d9921664cd99b28b01e376b0e03539bc9301e576b1603559bca301e942ae5429976b2603599bc8b79236c6cdba136e90e42d3ae9136364dd295d645b58a32f68eb263cd296a265a8b9b0b66cd52d404b5a935c45563159d29695a94bd0ba19 ++
      wordBlock 18 9 0x156ce5a40d502e36a2ce9924dc4634c98f354d903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible17Modes.m3484.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨206,
      wordBlock 18 60 0x3664cea1b3ac6ceb4c4cd993c2d558d956765640d59135664d68435a561695b5ad3232468c99a33668d20634a98ed863da2949126a8b9ad326b5c2c078b81a2e468d02b346acd4a9380d5301e4ed6560358ed6650ab952a4da1b39e4936364dd255c645b19232369686e6c2d2d404d7113a8713c2a5610d681a948d1381a570b16632970b26234 ++
      wordBlock 18 12 0x39200da8b3a648eba34dc456da5969926c649b694b4812d6b4d913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible17Modes.m3484.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨210,
      wordBlock 18 60 0xad226e7124c91933664f0b5567655b4559036c6b5b2666d2a5d03374911d2747a069e8437ad31eb5cac2bab429ad206d0f6b49d2d6d1b92353a19589d1b15e6e865d0ae781cde274ac07ab11dae46ad1abb52a6dc2cb81cd36365606d5c645b0b56d646e649da647a649ea64af44ad4c9bb192ed125a069d8437664ed073b8476e505570b16632 ++
      wordBlock 18 8 0x5a86db5adb42b936ce5b355db5c796b5eba3⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible17Modes.m3484.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨211,
      wordBlock 18 60 0x7a98eb672adc4ab716b9c4aeda54cd993c65559d9584259b2969025a56d6a1c6c6b5b26674911d99077651e48579235e91a7a871eb4cad116bc65b43dad274b9236e4c8b9402e6caba40ae91a4e4695dac588d1b01e6c579d02bb40aedc2cb72b2e6724d8d9581b5b0b16d6476a31dba4786b5eba4bb349b8427610ed073570b16672781d6b11e ++
      wordBlock 18 10 0x6d115b5adb52a136d64dc595a1c5698ddb4c76d71e5ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible17Modes.m3484.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨212,
      wordBlock 18 60 0xbb6b13c2d4f1955244558d956d155c4559035644d5d946c6b5b4a96e101bb61749d1d99077651e4457a20dea8bac0bab4a9ad402d0f6b49d2d711b7652e11bb9235301e4e5613b59589d1b01e6ed65d4a9776b1e035ac07ad0abb52a6ddac4d8c557495b0b56c645b195da6476a2ddba47a991eba4ad326ec64bb1955631ad406e445781d6e0f5 ++
      wordBlock 18 17 0x2d68e55b39eb5b4db5956c95b355db4976d2ddb5976d6ddb63796b5e9907b6b2b489bb0b6ecad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible17Modes.m3484.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨213,
      wordBlock 18 60 0x55b455791573515d9459b29d07676101dd9479215e48d7a101e91a7a569eb4c7ad72b0aeacc1ab481ad2a6b500ad6a6d076b4bd2e01db9216e48d4c0793a194ed655dac580d5b11e6e865bb59742b9d4a9780d6b01eae46ad4a9b56a6ddacb99c936364dd295d645b0b56d626e649da8976e91e992ad3253c625a569bba17a10abc62599cae0f5 ++
      wordBlock 18 13 0x15accb491ad276b4c1ad02eb42b95b4c76d31db5cad2253b614f0b55636⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible17Modes.m3484.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨214,
      wordBlock 18 60 0x76d6de5ad7ae8eb489adb4ab6d64f0b5567255c4559035664d69586c6b5b4816d2a5bb617a101ea8bac99ab4a9af68ad076b43dad711b8076e4c84ed655c2a6e069b91a6ec65bb59752a5e035b40aed0abb46aed4a9b99c936765606d6c2d5b189b99276a25da8b76e8de1ad7a64ab076af3493c2a4f189681a7a10ab501b5406e11d598cab11e ++
      wordBlock 18 11 0x156ce55b5958d04c479b9584db3936d65686d6cd276c6ddb4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible17Modes.m3484.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31211.fits)
  all_goals decide +kernel

theorem span3484 : BetaIrreducible17Modes.m3484.Ranked models[3]! BetaPrefixes.p331 49 79 :=
  (((((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=64) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=65) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=66) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=67) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=68) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=69) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=70) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=71) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=72) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=73) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=74) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=75) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=76) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=77) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=78) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible17Rows3
