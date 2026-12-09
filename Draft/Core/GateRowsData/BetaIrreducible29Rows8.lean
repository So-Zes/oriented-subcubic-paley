module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible29Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible29Rows8

def input0 : Chunk := ⟨238,
      wordBlock 18 55 0x2615c1ab2630ad8ed9a50f10d6b439021891064c91a46a30ae8f2b652f69a86e6b5cad0a6bc2ab43dadd12b8076e11bb8910328115e4c65021ab3656339735ad713b6112dcd6ba11033a216344654c9a86ab446b41d2d0f1b510ed444b7346dd13b846833661664c64cd8f0aae11d0d6a8695c8ca0652819aa36bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible29Modes.m3004.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨239,
      wordBlock 18 60 0x8c2b43ba58c2a250f00d41839068ed9a5cd0b43c833060ce9035a80d6b439021610c59901923464c819b2868421a56e32808cd9a3cad94bda628099b2a6a1bac0bab902af192bc65b43dadd12b7652e8420d1083502958ce5cd6b6112dd16b8462e84498a166acaad11ad074b510ed444b846ae44494a1262849aa32bc62b41cc59941932abc66 ++
      wordBlock 18 3 0x55061ab203ba4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible29Modes.m3004.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨240,
      wordBlock 18 58 0xee8055001a46c6ac90ee9650f1b634435010d6a052f61540456f11620c599019524695b8c2ba3b618f2b652f698076624498a02b429ad102b445af196d0f6b49d2d440b5bc6e01db910068441ab365cd6af0babcaeb41c2d713b6112e118ba1125283b43c6dcd1b744464cd8ca1a528498a126a8c0cd8452f1166523cae94a066a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible29Modes.m3004.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨241,
      wordBlock 18 48 0x94bca6ac80e40864c81ab3230ae8ed863d628f6aa52f698076b440b41dad6f1b8076e4c8b9b2ae8421ab365cd6b41c2d8d4b745ae118166465cd19ab2ab506b43c6dcd10d6a452f419334695a94bd26accaf18ae4cd0ce8435aa1665064ca8ca063cae94a066a8dad10abc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible29Modes.m3004.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨242,
      wordBlock 18 60 0x1ab2a6ac8ae11832660d6b438420e40852f61520455011620c58d01932065051952466ca1a108691a1a560695b8ca023b618f0b652f0952065cd298076628099b2a6a899aa2eb440ad416b842b40ced076b5c46e01db846ee4c8b9b2ae8420cc04530115e4e3c66958ce5cd6b5c4edcd60ce8a52831664ebc620cd8435aa1932a328194a06bc66 ++
      wordBlock 18 7 0x250f6ae102e8408c2a250f016444691d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible29Modes.m3004.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨243,
      wordBlock 18 56 0x164406aca8ed8a3b66943c6d8d1b80703ba115204550115e4458831644c69581ab32336694a0256f198a026a8bac0bad843b734ae11b8f59a5633b5c4ed8d4ba11033a28f2a652339ab2ab446b41d2d0f1b510ed444b7346dd13b933035a91a56a523494bd25cd49a8726acc0ce8435aa14bc458d41932a328194a06bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible29Modes.m3004.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨244,
      wordBlock 18 58 0x8c2b6e01b8c2a250f4ba1143ba119414691a1ab3232808ed863cad8f58a528098a0266caae40abc2aaf196d033b644ee01db846ee244b910057938cd8633a1958ceb42ab41c2d8d4ba11033621664464cc948ce5cd198a166acab41d2d0f1b5112dd130d6a452f41664e3c2a9ab32dcd4b8476e4450cd8435aa14bc458d41932a6a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible29Modes.m3004.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨245,
      wordBlock 18 56 0xba10230a80d41839011ab2a30a9ae11ad0f20d6b455011620c591316640648d19320691a1a56e3b618f2b652f094bda624498a0266ca9aa2eb440af196d0f6b846ee4c8ba10833010d108350214a0453018f19a5cd6b41c2d713b6112dd1694a0e6285b41d252849aa32bc62b911433611665064ca8ca066a8dad10abc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible29Modes.m3004.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨246,
      wordBlock 18 54 0xac0a6bc29b5bd2e6cc1644c69581ab3230ae8ed863ba18f58a3daa94bda62809aa2eb429b644edcd2b8076e11bb94006acd9735abc2eaf2bad713b6352dcd6b846059919734662859ab2ad0f1b540edcd1b7446dd130d6a452f419334695a8ca1a52f49ab32e4cd0ce8435aa1665064ca1a572328194bc66a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible29Modes.m3004.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨247,
      wordBlock 18 54 0x9856a615c943da50f08ed8a50f19ab2032660ee8458d01932065051a4686acc8ed863d6294bc26a1bb40cee01db846ee84215e4e33618ce863c66958ce5cd6b6352dd1619532523397346b446b43c6d0f4b540edcd1b744ee4cc14bd059931a56a3c2a94bd2e11d0cd8433a10d6a859941932a6a1daf19ae4ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible29Modes.m3004.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨248,
      wordBlock 18 60 0x1764c691d8c2a654830d40435ad0e408548116648624419520691a1a56c6b5c8cd9a34a98ed86503394a02601d98a026a899aa2e6b5cac0babc2ab41dad843b744ae01db846ee2440cc04528114c0457931611065028f59a5633acc06d673b6112e118ba1123ca9948ce6a1aad11ad074b5112e11a1664e3c2a948d2d0730d6a8695c94a06bc66 ++
      wordBlock 18 6 0x9856c59101ac7630a80ee885911⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible29Modes.m3004.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨249,
      wordBlock 18 53 0x3ba00ee886aca8ed8a3b66b9b303ba11610c5990192346acc1ad72336694a02628099b2ab02eaf196bdaab41dad843b734ae440b9b2a33618ce865633ad6aad070b6352e8440ce88599198a166acaad11ad074b43c6d443b511035a914bd252f49aa3033a10d6a852f11635064ca8f0ba52f19aa36bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible29Modes.m3004.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨250,
      wordBlock 18 51 0x230ad8c2a650f10d6b464c91a46a30ae94bda56f198a026a1baf0aad0f6b8076e11bb8912e91a0ca0457931621065021a1106acd958ce5cd6ad0aabc2eaf2bad844b735ae8440ce8858d19a86ad074b43c6d503b744ee11a1664c64cd94a126a8cb8476e4cd0d6a852f1166523cae94a066a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible29Modes.m3004.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨251,
      wordBlock 18 59 0x6ac89857039001ab2630ad0d41858d68ed9a52f21610c58d01891064c81a108691a8c2ba3cad94bda6a1b9ad72b500b43dad274b744ae01db8912e500b9b2ae8420ca0435021611064421ab3656339735ad673b6112dd16b84623ca99734662859ab2ad074b43c6d443b5112dcd1b84683366948d2bc6219328695c8ca0652819aa36bc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible29Modes.m3004.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨294,
      wordBlock 18 52 0x6c6b5bdaa741d9e843b43dad6f1b846f30add856f6b5c6d6a9bba56f199d281b5c4edcd6ba1133502d940b674bda5736a8d6c2a5b1aa6e119b8816e219ba66741d1d8817a216d074b43c6d443b744ee11acc2a75303d85736302d9d31d0737610ee11db933730aecca19d844ad40ae502cca075281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible29Modes.m3004.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨295,
      wordBlock 18 58 0xb9b22b5adb5c5ab1a8d43c1b1ad6f189d03377651e843acc1ad0f6b5402dd94b9322e6caba46b30add48d35280d4c1b615bd8a036b5c6ee95bc66741c1e442b43c2d673b735add16b8462e844cc2a33502d58cf674bda5736a8d741d1e845ad11ab506b41d2e11ad846b615cd9a31b8427610dea8caf18b3366d4a11ea8dad40abc66⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible29Modes.m3004.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨297,
      wordBlock 18 57 0x1e15cdad69dd947a102b5a9b43dad6f1b9402e6caced8752f4d5c5b648dd9a276b5c6f199d0707910ad0f0b745ae118cd40b5231da5736a8d6c2a5b1a96c6a9b8866e989ba6676205d9917a216b446b43d2e11ab933330a9ccc0b3362d856b615cd8a176302d9a35bba1af18ae4cdcc2bb328676651ea8dad10ab502af19ae502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible29Modes.m3004.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨301,
      wordBlock 18 54 0x6c6b5bc62741d9e840ad402d0f6b5c46e11bb93233b61d4a035913d856f6a8c6c6a1bc66741c1e442b43c2d713b735ae118ba11330a8d8563674bdaa35b0a96e119b8816e989ba66741d1e845ad11ad074b5112d503b7446e11acc2a73302d4a0f611ad8a17668c7620eb501af189d9947aa36b442ad40b3361⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible29Modes.m3004.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨302,
      wordBlock 18 58 0x7856ddd9178571bdaa76201dd947a56ad0f6b9b2b30adcd4073b61d4c035913d8077611bd856db5aa7a572b301ad6aabc2eaf2bad301b5c4ed8d4b735ae118cc2a3668bd9d2f6a8d6c2a5b1a96c6a9b8816e219d9917a216d0f1b43d2d503b7446dd13b933330a9ccd8b5283d856b6285d9a37674c7620ee4cdcca1b571176651ea8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible29Modes.m3004.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨304,
      wordBlock 18 55 0x36b5bac6a9b1ad6f6a9d0767a10eb505b41dad500b5c46e01db846ee244ced875280d644f615bdad71bc6674a05e81c7a876b301ad0aad713b6112e118cc2a36158d9d2f695cdac75b0a96c6a9b8466e205ba666ee89d074b41d2d444b744ee11acc2a7611ad9d31d0737664eb501b41cf3366d5c45d844ad40b5281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible29Modes.m3004.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨308,
      wordBlock 18 57 0x3dad8f5903b6614c0c5cd11764c630218c1738860d2a435ad0f6a852f61932630ae8f2b6503394a1a56f1980766a1b9ad73302ecc2b734a9ce40b5033d856f6689da4685844194086acd958ce5cd6cd40b5231d9d2f695c195333302d4c0f611ad857363050cd9864cd8ca1a3c2a948d26a1c0d6a852f18ca066a8dcca075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible29Modes.m3004.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨309,
      wordBlock 18 60 0xf6b46300d5bd85cd60cc0835ac0ed9a3ca89807033060ce8035a80d6b452f0166405d941932066ca1ad72302e8ca023c2c8f2b65033948da5280989126280992366a1bcc0bb30adcca033902d48d35306d5c4b5716d856f6300da46b6b5c0d40858841910a56339735b30a8cd40b5633d9d2f6884da573615c94a126a1cccc1864ca8f0ba6a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible29Modes.m3004.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨310,
      wordBlock 18 60 0xce9453031734630a9940c73901d644767480ce8035a80d6b452f61540459131765065481a56e30ae8f0b63cad949d2528695206563197652601d9891264cd9aa266a8b9ab27302ecc2b73360cd2a75300d52075501d620f5913d807767490cc0458841ab365cd6d8463674bdaa365283d9a32328694a126a8c14bc459948f0ba6a8dccc075713 ++
      wordBlock 18 6 0xf6b46500ce40369581735a3ba5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible29Modes.m3004.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨311,
      wordBlock 18 57 0x250368ce8a3ba2940c6668d0cc1834a90ed843daa1765064c88c2ba3ba18f58a528697652601d99337302ece40b3b61d58c75716da56b6b5c1ab3664cacd40b5231d940b654ada5705991195333362d8a176302d9a3435a919334695a8ca1a52f4973526acccc2bb3306d9d2833a10d6a852f11635064ca8f0ba52f19aa373281⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible29Modes.m3004.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨312,
      wordBlock 18 60 0x8ee8a3ca89520e601acc0ab54830cc1835ad0e4083b610f6a855011634865051952066ca1a46869588ca023b618f0b6503394a0252f0952065cd29aa266a8bccd833b61d5c4b5716d620f615bd9b2b691a0cc04530115e4c64428f19a5cd6cc2a36158d9d2e5283cc2a73302d4c0f63051664f3306d5c4433610d6a864ca8ca066a1dd4a075713 ++
      wordBlock 18 3 0x356f614c0e302a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible29Modes.m3004.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨313,
      wordBlock 18 58 0x18c0c6500940d83da914c0f39010f6a855011765069581ad72302e8ca023ba18f58a5033948da548198a026a8bcc0bb34a9ced875073d4c035883d644f611bd856f6300da56b6b5c8f59a56339932b30a8d8463654ad9a2f695c163475283d9d3033660d6a452f41a56a52349a8733366d5c47674a0ce8435aa16352328194a075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible29Modes.m3004.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨314,
      wordBlock 18 53 0x3dad0ed885d9318c16302a0ed845d941941632808f0b63cad8f58a503394a02601d98a02648dce40b3b61d40cf59138ce8656339932b30a8cd40b654ada570336219330654c98a173302d856b6305d9a37674c0d6a452f41664c695a973526a8c9ab336284d9d2833a114bc458d41932a6a1dccd875713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible29Modes.m3004.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨315,
      wordBlock 18 60 0x8c2a63a628e99833060ce8035ad14bc052f61540459131765064451932065481a46869581a56e32808f2b6528094bc252f697652624498a026a8bccd833b61d5c4b5716d620f5913d8c03648dd9b2b691a0cc0434420d40853011621068449735b30a8d8463674b98a166acacc2a75303d846b628594a126a8cccc1b57111932a52819aa375713 ++
      wordBlock 18 3 0x230ad8ee943302⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible29Modes.m3004.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨316,
      wordBlock 18 54 0x18c0c6500940d85303176463ba2ce4043daa1765069588c2ba32808ee863d628f6aa528094a1a601d9aa2f302eccd8334a9ced875300d54075883d846f695a1ab3664cacc2a36118d9a2f695c9ab2b615ad9d3035a919334695a94bd26acccca1833a10d6a852f11635232818f0ba3cae94bc66a8dccc075713⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible29Modes.m3004.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨317,
      wordBlock 18 60 0x8c0aa33a29806a6ac8cc0ab3b62d5bd033060ed843daa1765064c8194163b618ee863c2d8f58a503394bc256f1976533300ced875033d5bc75716d644f611b15e4e33a18f19a56339735b6118da5736b1d0ce88654c9a86a6acaccd8b611ad856b615cd8c17674c0d6a452f41a56a52f49ab333306d9d2833a10d6a852f11932a6a1dccd875713 ++
      wordBlock 18 1 0x3b62⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible29Modes.m3004.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3004 : BetaIrreducible29Modes.m3004.Ranked models[3]! BetaPrefixes.p331 88 118 :=
  (((((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible29Rows8
