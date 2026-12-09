module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible8Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible8Rows8

def input0 : Chunk := ⟨223,
      wordBlock 18 60 0x5ad2ed910569115a74761dae8ca4e9995033549d156d155bc566ca5a409691a6c6b5b3a26d119d84676201d99279215e48d7ad32b02ead2a6d446b5206e302b9236e4c9ba4693a2e58d31ba2eb535ae71a4d8b936464dd85382e76911da7476e51e08dac19ab466b444ed4f16e119ba66741d2d0744e199b0466e199b9a274111d081ac11ad044 ++
      wordBlock 18 1 0x15910⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible8Modes.m3054.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨238,
      wordBlock 18 60 0xd69454f6943465ad696bda635cba32834810d6b4524414bd859031a214695b1ad7230a98f2b650f194bda56f19734a624499236668d9ad72b02eac99ab4a9b4c0ed903b644edcd2b8912e485b9236e4c9ba46839a515358634b8c206608598d32661db535adc33b73c839aa153c468ca8c8ba6c85ac19ae0cabb32ab446b744c39a215346d4d1 ++
      wordBlock 18 6 0xae0b46b1b98d6ed833ba076634b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible8Modes.m3054.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨239,
      wordBlock 18 60 0x1a4626b4b9ad6c55100d6945b9494b5a5ad696bdae8cabb07435ac0d6b439021491053031635862851921466ca1a4086b5c8ca16503394a0252f6976526a1b9ad326b5cac0bab266ad402b902af192dd10b9236e6ca0e19a5c74ae19ad594b71c2e71a0cea8539418d725a339b0766c859b236dc44bb1126285b41d0559498a3662caac11adc74 ++
      wordBlock 18 4 0x16c0c5b13194006900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible8Modes.m3054.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨240,
      wordBlock 18 60 0x1a462bc2dba10035a5153d868c9bb236ed00bb46033a50d6b4524415bc459031644c644419324695b8c0ba30a98d2063b618f0b6527494a0256f197652668dac0bab42ead2a6b500af182bc64b43dad6f1b6346d903b8074628d8c2063aa8971d2608598d32d046b71c2e085153c458f118d725ad19b2166c8db53c6dc440e58454d115652628d ++
      wordBlock 18 5 0x2e81b16c4ed8331940c6903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible8Modes.m3054.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨241,
      wordBlock 18 57 0x69181ac6835a516b445af10d6b456f11635869021a4686aca8f6aa523694bda5d94980766280992166b4c9ad72d076b7652e01db8c0ae485b9236e91a0e1983baa15358675c8c206508198a22661dae19ad046b4206d4d60e6a854f18c8ba3a818f2065a8196b466ccaac19ad0d1bb112ecca0ce8a5cd18eaa662cab71d2dcf1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible8Modes.m3054.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨242,
      wordBlock 18 60 0xbb07438810ed843da20f6a852f61a21469021a56e32808d2a63b618f68a3daa940ce52f294bda601d98a02b1aaac99ab440ad2a6b846b40ced0f2b6346dcd2b8076e302b9102e503b9b2ae91a0e69455138eaa25cf2982166288ae19adc33b73cae71a0d58439aa153c65ad19b0766c859b236dd03bb40833a2b744c39a21534462ca98b2ad103 ++
      wordBlock 18 6 0x1ac6c5b0316c4c6503af0b652d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible8Modes.m3054.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨243,
      wordBlock 18 60 0xae182368194b5a6d4c9b5703da20f6a857941640c591318910654b1ab286b5c8c99a34a98ed86503394bda5d949a86e6a88ac0bab440ad2a6d244b59d2d913b846ee244b9102e6ca0eea8551318d2c675c8eaa25c7498d305394153c458f18c8ba3a8196a065ad197206b066af40ad4f1b7112ec44bb32ad074b7344396115346b046b4112dcf1 ++
      wordBlock 18 7 0x2615b1ac0869031a46e615c98d2e675c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible8Modes.m3054.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨244,
      wordBlock 18 60 0xad182e8cabb07435ad0ed843ba21640c59131a21469021a468695b8ca163b618f586524494a025d949921666ca9ad72bc60b40ced274b5102d674b5b46d6f1b8076e2440e6943baa18a363baa98216634cb5442dc70b9c6839aa18d70655c8ea063c8196a065af19b0766c859b32ad474b7112e0cabb112ecca195326285b911039a298a36d103 ++
      wordBlock 18 11 0x2d8331ac6ab02daf0b6e81d8c21435a50dd845ad116bc632ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible8Modes.m3054.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨245,
      wordBlock 18 60 0xd69652d6b63c6e8cabb07435ad16358590318c0864441921466ca1a408691a1a56e33a28ed863cad9491252f294bda5d9499b2a6a1b9aa22b266ad2a6b846af182bc64b644edd108eaa25c74ae19adc70b9c6833aa0d58439aa153c458f18c8ba3a81968ce5ad196bc66c8db51d2dc440ce8a6285b91103961156523aa998a3662cab5346dc74 ++
      wordBlock 18 5 0x5b0316c4c6503af0b6d8d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible8Modes.m3054.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨246,
      wordBlock 18 60 0xf6a857941640c674c1a56c6aca1ad306b5c8c0ba30a98d20634a98ed863ba28f58650f1952065d9498076648d99a366a1b9aa226b5cac0bab0a9ad0bad076b511ae01db9236e4c9b940c3baa1535a30818eaa25c7498216d046b535854f1163c63c8196a065ad197206b066b4346dc44bb112eccabb46adcd10e58454d18eaa65cf1ac11adcf1 ++
      wordBlock 18 7 0x691b1ac6a50f619c6ab8600d6b43da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible8Modes.m3054.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨247,
      wordBlock 18 60 0xed843ba20f68852f615bc457941635859031765068851a408691a1a56c6aca8ca023b618f0b63d61940ce523694a0252f695bc6601d98a026b5cac91ab266b40ced0f2b59d2d913b8c0ae6ca0e6943baa19d723baa982166288ae19ae71a0ceaa3a8196b466c8dbb112eccabb46a3ca997346dcd10e68a3aa9970ce5cf198b2ad103b71d2dcf1 ++
      wordBlock 18 7 0x6b1aaf0b45ad116bc652d6ba32aec1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible8Modes.m3054.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨248,
      wordBlock 18 60 0x1940ee8408c216634bae1805b9494b5ae8ca0e2043da20f6a852f61640c59131a21469021a56c6b5c8c0ba34a98ed863da294bda601d9a86e6a88ac0bab266ad102b4a9b734ae01db891039a51544e3aa898216634cb70cc356114e5054f1163c4635c8ea065ad196bc66c1d9b2166c8db53c6eccabb40a5233b41d2dd13b8468396115346b046 ++
      wordBlock 18 2 0x1ac6c5b03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible8Modes.m3054.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨249,
      wordBlock 18 60 0x1540065001ac68551016b445af194b5835ad0ee8852f615bc464851ab2a32858ed863da294a0252f699b2a6b4c9ad72b02eac99abc60b43dae11bb92343baa18d2c675c971d2634cb5442dc70b9c6853948c8ba3a81968ce5ad196bc6621d9b0766c859b236b066b444eec44bb32a3ca9973466285b41d2dcd1156523aa998a36b046b4112dc74 ++
      wordBlock 18 1 0x3500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible8Modes.m3054.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨250,
      wordBlock 18 60 0x1940250f6ba07435a5153da32ad94346635c0d6b4524415110590319214691a1a56e30a98ca163cad943c6527494a0256f197652668dac0bab4a9af182d0f6b640ee2440e69454d618a363081973ca608598d32661db411adc700d5845394153c6621d9b2166c8dac19ab466b4346d113b53c6ec44bb32ab446b511039a215346628dac11adc74 ++
      wordBlock 18 1 0x250d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible8Modes.m3054.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨251,
      wordBlock 18 60 0xba10054f616e5250d196b5a5af699076e8ca0d6b438460e40858d61921466ca1a4086b5c8ca0234a9943c6528094bda56f198076628099216668d99b2a6b5cac0bab0a9ac99ab902b49d2d303b511ae244b9236e4c9ba468386615358634b8c206508198a22661dae19833aa14e5054f118d7068cab434433a2948ced0741534662caac11ad044 ++
      wordBlock 18 6 0x1ac6c69001a462d846b634ad8d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible8Modes.m3054.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨294,
      wordBlock 18 54 0x7a52eb5a5d4b59e95bad6b752f66e6b6d4f6d8d6db1adb43dad913b9236e91acc99b5274d644f615bd9235b9a56e8bad4d6b70cf634bd9875b0666e6a9da4478235e88dac19ab466b53c6ed02cda073761d444f5313d8d71b1aa741d2d0f1b846b30a9d8571b0466e689d044b440ed4d1b840b3081d8217634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible8Modes.m3054.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨295,
      wordBlock 18 60 0xdad2f6b5b771c2e7187853332ad77651e15cac0bab500b43dad303b7442e11bb9236e500b9b2ae91ad40cf5233d953366cadad336b5c6e8b9d594771d2b866b5442d594b71c2e103b8b2ae71ad840f634bd9c61b0666e6a9d19476911da74ac19adc44cdc0b5113d4c4f631ad8d7367026e119ba66b5113615cd8a15b86674112b046b440f628d ++
      wordBlock 18 5 0x35af6d435b52d6d43db52f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible8Modes.m3054.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨297,
      wordBlock 18 60 0xd4345b1ad6f6a9d07677651e48d7a102d0f6b9b2ae91aced8750f1d4a035674d80776280da40b691adac6b6b4cdad71d046771d2b866b535ae2caceaa76288d8b2b67186c199b9aa76911da7476a05db9478235ea44ac19ab466af40adc44bb32b3161cda0736a9cdd87608d6c2a5bba2b43c73302d9a35b0466c205b8666e689d081b53473081 ++
      wordBlock 18 6 0xad696b1adad6b6d794b9c61b8a8⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible8Modes.m3054.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨301,
      wordBlock 18 60 0xdaa236b4bdad6ddc70b9c633aa8761d9da337b236b666b946eec1dccab7362ed6c4db3a26e981bb6176119dd9479111e48dacc0ad244b49d2d913b7442e244b940ee6cacca1734a9ced875710d644f6485d9a2366cada409d594771d2e2cab9c6b3961ceaa5b8a96e6a9da81b53c73702d8d71b846b540f62856e199b9a2b5346d513d8a37634c ++
      wordBlock 18 9 0x1e94bad69752d66f181bda56f6b6d6d6b5bdad710⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible8Modes.m3054.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨302,
      wordBlock 18 60 0xdad2f6b5bceaa2b702b946f50d1d6a05b1ad6f6a9d07676101dd9479235e8407aa21ea89b43dad6d1b5bc6d913b7652e503b9b2b3b61d80776b4cdad71b8606e585baa874119dc74b535b39616c199b8a9769d1db9478235ea44ac19abd02bb112eccacc5873681cdaa5b88176206b446b43c6d503d9a35b04674206d513cc2076085d9c6b675c ++
      wordBlock 18 4 0xad696b1adb5e5350f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible8Modes.m3054.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨304,
      wordBlock 18 57 0x1e94bac695b9ad761c2b1a2b946f3561d8d6db1ad76101e840b43dae440b940f30adcd2a73881ced875233d49d35913d856db9a5b70cf3085ceaa7634b6e2a5d19476911da7476e51e08d7a236b066b444ed4f1b832aeccabb40b5313d8237635c6c6a9b8816e999d074b540f615c6c119b9a274112d4d1b544ee102d8217634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible8Modes.m3054.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨308,
      wordBlock 18 59 0x3dad18c0c35a51b32a539496e52621bcd8b835ad0f6a852f614c0c59031644c64c91a56c6b5c8f2b63daa94912601d9ad735233d640f5913d856f6303d9217648dd9d276885da46854d618d2e308195346608599874356114e5054f118d72322e9b0766c859b2366ccacc5873681cdaa73761d444f5313948cf30a90e68854d18e8bb634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible8Modes.m3054.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨309,
      wordBlock 18 60 0x154423bac0d69652d696b5a5af696e53362ecd99b3680cdaa35680d8d6c33a50d6b035ad14bd85303163585d9418c0864851a4086b5c8c99a32858ce8a3cad94a0252f297652624499b2a6a1b9ad733285ce40b5233d5c43615bd95336b4cd840f634bd9c6033aa8c8ba5a339b21737020ce8a523398a175303d8c0855948e8ba628dd8d33671a ++
      wordBlock 18 2 0x154006500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible8Modes.m3054.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨310,
      wordBlock 18 60 0xf6b03dad14c0065030d69454f69b113362ed887433a50d6b455031640c591319110654b1a56e30a98ca163b618f0b65d949a86e6a89ccc033881d4c035503d640f5913d9a2454d68c2063aa8953466085998773961ceaa75513d98745394153c458f118d723a81968ce5a8196bc66c1dcc58736a916344654cd8a1454d18eaa6628dd8217634c ++
      wordBlock 18 2 0x174406318⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible8Modes.m3054.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨311,
      wordBlock 18 60 0xcc8bb362e0d6b43daa17344691a1ab2a32468ee8a523694bda601d99216668dcc0bb3902d4a0356f1d8a036300da40b691adac6b6b5c0e1983baa153585cf119d7230818eeaa5081953465c7498a22661dceaa76288d9c603561153c6322e8ea063c8196a065ad196bc73681cdaa73702cdd87608dd9c0833a2ccc0b6302d9a3462ca98b2b671a ++
      wordBlock 18 3 0x63000d694631a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible8Modes.m3054.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨312,
      wordBlock 18 60 0x1940c631a1b32b362e0f6a852f61540c58d61640c64c91a56e32468c99a32808ce8a5033948da52809520666ca9a86e6a889aa273280cd2a73b61d40cf5481d644f6280d9a2366cada21455138eaa25cf2982166288cc2173961d544f6288d9c6033aa0d58439aa153c458f18c8ba3a81968ce6c1d9b21737020ce8b3302d8c0862ca98b2b671a ++
      wordBlock 18 2 0x1744c6300⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible8Modes.m3054.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨313,
      wordBlock 18 60 0x1b4086d1a18c0c65039806f68801b32a53940f6a852f614c0c55031734464c91ad72302e8d2063ba2940ce524494bda5d94989126a1b9aa233881d644c3baa1544c634b19d723aa8971d33961ceaa75513d840f634b0d58458f18c8ba3a818f2065a3396a065af1cda0736a9cdc0b3761d444f5681948ce5cd1d4c0f674c15344634cd8d33671a ++
      wordBlock 18 1 0x651b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible8Modes.m3054.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨314,
      wordBlock 18 60 0x94e5332ad0ce9033a50d6b43b610f6a8527417650695b8ca163ba28f586503394a02601d9891266ca9ad733285ccc033364ced875033d49d35280d4c035903d644f648dd9b2b6885da40b691a0e6943baa173c4675c8eeaa6085ceaa4539418d723a8196b465af1988766c1d9b2166c8d9b32b3681cdaa7635c8f2a7674c15650634cd440f671a ++
      wordBlock 18 10 0xcc8b758331540063001940231aa1544035a51b32a32ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible8Modes.m3054.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨315,
      wordBlock 18 58 0x18c0035a5cd8b833020ce9435ad14bd85503163585d9418c0864441921464c98c99a32858ce8a3cad948da52f69765266ca9a86e6a89cca173481cd2a73b61d49d35913d923766ca8eaa254d1971d33961ceaa75513d9c6033aa0d58439aa163c6322e968ce5ad196bc737020ce8a6285ccc0b63021534455948eaa6628dd8a37671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible8Modes.m3054.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨316,
      wordBlock 18 60 0xd6b43da20f6a8550315e505cd117650648519324654b1a56c6aca1ad3230a98d2063ba28f5863da2943c6601d99b2a6a1b9aa226b5ccc0bb3b61d62075903d644f601dd92376689dac683baa153585cf119d7230818eaa254d1971d26085998773961ceaa755138f2065a3396a073681cdaa7608dd9c0b668dd9d303961153463aa9d9c6b675c ++
      wordBlock 18 11 0x6d1a1940f5636da567695b0d6946cca96e526c44cd8b83446⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible8Modes.m3054.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3054 : BetaIrreducible8Modes.m3054.Ranked models[3]! BetaPrefixes.p331 87 117 :=
  (((((ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible8Rows8
