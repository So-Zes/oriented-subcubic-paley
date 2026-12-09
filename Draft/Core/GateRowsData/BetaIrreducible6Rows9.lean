module

public import Draft.Core.GateRowsData.Suffix21212
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible6Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible6Rows9

def input0 : Chunk := ⟨3,
      wordBlock 18 60 0xa69929b18a83caa11aaa982aac9aac62c074b2b2815ad05b581992076501dac08bd823a409bc4295b0ad842da510bd845ad11b284b4b136aa102e85b5a1cad8734a203588bda2a1b900ae42f691bca4ac9932b69910a6462a11ba89c2a6f1ab192c0f6b132420f286344115b046b416d109bc82da212d3214a985b46181b89bca9b1baa992ab1b ++
      wordBlock 18 55 0x2ace06d8c4d9589b3a468da9b3a2488898d62a1e908d64688a49829710a744ec670b2442c91306d8426ca0ae88474c1365226caa9b2aa902aa99ac67404e9015ac09524454b872a24a88b34481dad8807a40359123646f6a5c4a9913a646ac2f6b1bd811ac0634419590856440f21153045ac8635a281d8a20248d2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible6Modes.m4782.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨7,
      wordBlock 18 60 0xd12a744ad659d9979469a25aba2701d1c68871e4a9a64a83caa11aaa982aac9aac62c074b2b2acb1bc42a71159c74431d64cb2b72d61d1d334d12652a19992676519dac689c1aba46b695c1ad709c1cdaaa446e96d6a64629d12a9bc6c270b1326c6cab1bcb115bc52a31b5cc8d932918cad674749d2d2d94a9709d296d1aa46ac274c52a7291a ++
      wordBlock 18 60 0xa499a9d13b133ac910b244f2363c92172488d1a374913d2a21948165e55c5ac71a35cd94a8bcaa6caaa99acacec65671b61c744f2d63d153191ac6a201aa607264a9d10a9326a500ab182c0f2c4d931710c85674300d1a2195ad676b5a266689d1a276709d9c48d716b69913a646a991ba899aa2f6aa46ec2f6c52b71913c656f295bcad8f448d ++
      wordBlock 18 10 0x6a2169446d0c0d926064999999568e95a48d6a999ac60⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible6Modes.m4782.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨8,
      wordBlock 18 60 0x9206e48d2c42a71ca8c74431d64c846b2d61d344815ad05b58195b066481b5c076b022f608e9026f10a56c2b590b69442f6116b446ca12d2c4daa852a216d68734a201d88bda26f18a86e402b90bda46ca91bca4cadc456f14a8c5c4b1918c856f2364ca46340add122020f2106b31ca9083d82da212d3214a985b46281bc52a71b59c72b74b4c ++
      wordBlock 18 59 0x4d9589b381ba4870ae24888a87b2488c9237468dd2443491306d8426ca0ae884d948607626ca8a07b1d13cac6b2d63d153013a4056b025498687a2ac992a224cd2c4d931710c9d2746880ae902da411bda102b8807a20f6900d640f69123644c991bc646f6c644f448dd15274b49046b018d10856423a2103c845ac8620218d687346281d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible6Modes.m4782.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨10,
      wordBlock 18 60 0x2ae88c23330c00c5ac450b9195949525442bc42a71159c7593211acb2b72d61d1d334ca8d3448901e256b49792264409b1b280d4a6362a460ab1b2b694c02b336a9101e46d712035499d92b594b591402b52d2f14a8c5c4b1910c6d732918cad6744a8d2d2ca3a2515331ca928e90a91a2b688c236509d1442d52d331cadc744b291acb5934b4c ++
      wordBlock 18 60 0x336491260460751c2b4a0794635c92372b18d24434912d244cc23533651142b46d854074510bb1481c6d871d13ca40b2b1acb58c9a1e26e90c792460791d644a1012c60519c31364c9d274688240ac99132646c9992276a8a01e300d5102b440b5201e480cd2076489992274489d92b63500d5407652d27295bd123744a9d2d24930024e90a3a5 ++
      wordBlock 18 3 0xc42e32440c992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible6Modes.m4782.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨14,
      wordBlock 18 60 0x9a2166ace2d400bba42f688d03335400d63635e48dd9439400e9023ac6d38404ed853c2d4f5915033549d1584059d2568405a56d6b4c8ca02348194a0256d19734a601d98a0266ca9a86e6ac92cc0d342b5911a58859a078b02b2cc00b3a42e40cd23634c00e01e38c01302b4d0b53440540d554405891964405952638809521658809634a6880 ++
      wordBlock 18 45 0xd81e4c8d6642b4c0d5501e8c0d6501e980ace5033b6b15b598dbc8b3a53407530335952e501d9635a602e99338bba2396b5595b59d3232f63a40d52468d21656d62c8d8b3a22d40cd30335e54e3a44d1193d6355525642d5953168468e34a52859606e58d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible6Modes.m4782.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨15,
      wordBlock 18 60 0x4d5253d6355525642d59531681e5a119b6766da25b792759d1d88579a35e792ad40eba66aeb26db1bb933aea64bab2aeb1a4c0b932664e1013c2d4f59152445891168405a56d6b4c6c919bba474911d27475205d88076649e880b5402dd12b846ee244b9402e90259119d795bab39302b4d1013b63540d5544058919654977655e246ae40ee6ce ++
      wordBlock 18 47 0x130356ce95b3a26e216b302adbcad8d14c0cd336354075544674a15e2667911ab3035656d674c6ee89d881ad326dcd1b744d326054919615b5ad6db2806d201b4856d2a1bda574a01e28079222b264acc02b900b491ad300b5b5ad712b6442d912b8c02e900ba40ee918⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible6Modes.m4782.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨17,
      wordBlock 18 60 0xb6442e300ba402e9180c3d833631456c615c186b638818e34a3c2b948d652859a21668d29ab3ab503aeb26da64b6c6ee4ceba992eaca0ed843da214bd856f11765066ca1a56c6b4c8c0ba32808d2063cad94a02548195b465cd29807666cab4912d500b5b46e500bab3831ad0ed8c5d9519b3a302b8e20254859620258d29a202ba64b891ae6ce ++
      wordBlock 18 55 0x2b0f2980ac33a515e505b5c19d306dac1b6b632858dbcab302adbc6b6f2b511ad8d1b940c3b4b0f58c57958c0ce388594076602e9933ab303ae982e6d6bac60354916344654c1a64a32f68f34a6cadad11ad074b91103ba40f6b03dad1ad2c6b598d20234858d2a2548095bda6488acc02b900b491ad300b5b5ad6f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible6Modes.m4782.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨21,
      wordBlock 18 60 0x75a25d79476655e68d79e49e846ad40eba66aeb26da64b6b26db1bb933aea64bab2b3363cf44b3d61d4a175d13d75936caddb44b6d646c999b4816d2a5b8806f689d07675205e24479235e880ac91ab500b4912d274b5b46d903b891330adccd933902d4c035481d640f6485d9d276902da46b6b4ccf58dd48577656b903b891ae6cece40f3b63 ++
      wordBlock 18 50 0x7b6a9edacadbcabc60d6d335b59d6d736b1a78999e446acc0eb913ae982e6d6bac63548dd7441bba276206dcd1b911333026d215bda56f6b1d24674a01d48078a01e488acc02b900b491ad6d6b5bcad910b8c02e900ba40f3485cd4035500d64436488da40f6918dad2f6b596d9d9b689⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible6Modes.m4782.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨22,
      wordBlock 18 60 0xcd8c50f11456c59951857238818e34a3c2b948d6528596346681d9a21668d29ab3b3363cf44b3d61d4a175d64db2b76d640ce903b610f68852f615b44599217650654919b28695b1ad32328094a025cd298a0266ca9a86f3300ce40b5300d52075903d8c036485da40b6b4c962173d630ed8c66ce8e20254859620266ce9a2033903ced8f5485 ++
      wordBlock 18 60 0xdbc436f20dbd858d617344654b1b6b236f28dbdb5710d6d675b5cd6d9066d61ab3a30338e216501d958d658d6980ba64cecd40f3b4bd52375d100ce885549163463ac99686e5ac9973473712cdd276712d9d303ba40f6946b4b8d20234858d2a2548095b5a56f295bda6488993273485cd4033b64d54035910d92236900da40f6b590c3d831aa ++
      wordBlock 18 2 0x15532602b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible6Modes.m4782.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨24,
      wordBlock 18 60 0x558d5642d595316846ccd8f3ca9cf44b5285d744f5d64db2b76d12db590b02e2d400b5ad2e408bba42f688dd9439400e9024c0b938404ed853c2d540cd524456101624459d273300ce40b3b61d4c035481d5c4b5913d8c036749da40b691adad30b303348d4b3002e40cd03534c00dd9538078e3004c0ad34404ed8d5440589196440ce40f3b63 ++
      wordBlock 18 54 0x54078e5033b6b13c60561195b5956d8f5b59d6d7366882ce94d01d36654e02e38c0d303355119602ed62175d102d8d8bba236c6cdba44d9d93846cc2a73712d456f615c36648e9003a40ce918541d952465ad6f3485d95276900da40f6b4b2c8d8b3a234c0cd3a435e54e30238e90ea1e4d0b934464f58d5549⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible6Modes.m4782.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21212.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨0,
      wordBlock 18 60 0x476a923648899a2ace8ad92448d913389ba44b6954033840ba2da592d2e4cd2252a496d128468a91a32d31115945b45291a4b6894274852a620f28b68a427492d30942d25e549b1b2a86caa1e2ac6caba4310b8c5ad318d4c63646075195b470ad1c2d499d94635518d94749870ae1c2d8734a22338a86e2a1e92b3a4c2d250b89a1e498d5281d ++
      wordBlock 18 10 0x5364a1b6489324c48931234c4a931d2519124644d1d63⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible6Modes.m3324.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span4782 : BetaIrreducible6Modes.m4782.Ranked models[3]! BetaPrefixes.p33 2 12 :=
  ((((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append ((ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6)).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)))))

theorem span3324 : BetaIrreducible6Modes.m3324.Ranked models[3]! BetaPrefixes.p331 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10)


end Seven.GateBits.BetaIrreducible6Rows9
