module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible19Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible19Rows13

def input0 : Chunk := ⟨222,
      wordBlock 18 59 0x1561eaf3d5662a7a6aae7024d8d93c655606d62446ca19d28477651e1ad79235e880ac3dab505ae40abc65af44ad11bb4912d274b5326d903b9326e9024e1813a2955865d08678a31e9a2ac416b4d1b9c69362e4e0a95833571116c1d6ea05d193769d1db9478236d4f1b8336eccd558c5681a7664ee4cdb9415b0866e68ad103b5346e105⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible19Modes.m2566.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨223,
      wordBlock 18 60 0xaf3d5564657571ea43ad3c6b666b4459595b5ad716c2d6c999b48174911e0ad79235ea64ac3dab266acc1ab4c9af44add12b9b2ae91a55865634c7618de862ad346e043b935536294d91937665711166425b0756c446c199ba81761cdda44769cdda7476a06b066b7112e0cdbb112eccabb46938425a10ae4cd4e1895c746c219b8627410ed4d1 ++
      wordBlock 18 6 0xb5c79d270792b6d11eb5c59575e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible19Modes.m2566.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨238,
      wordBlock 18 58 0x15d7a56d69421a6a2b0d694376614b585b931a52e3af1948725c1cad99ae7020cbd8595b196b632f694a1a5a1cac3dab505af44ad11bb640ee902ba46834d114d3069a28c21a661aad346e71a8caba3a81968d25ad196bc6621c9b0726c859b336b066b444ed4f1b7112e51dbb33632868f0aae4cdb941439a215344634cb71d2e105⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible19Modes.m2566.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨239,
      wordBlock 18 60 0x9a8ac35a58f216521c94b5a5c1c98236b666b445832f60e34858d21656c65ad19b2a302e8cbda3cad940ce528094bc25a1c96a3266ca9a86eb0f6acc1ab445af196d500b610edd12b9322e6caba40ae91abb19439a014d3055908f3ca6aacae18ae71a14e50635c1a32a5a84972126c859b32a523498a12bc62b41cee44518d32b106b410ee045 ++
      wordBlock 18 6 0x15d7856d68dbda56d6982b63085⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible19Modes.m2566.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨240,
      wordBlock 18 60 0xba40c5b941a52e3af1ad3c6b701af11432f60ce903b6115524595b176506549196b469588cbda3cad94bda6a199aa2e6cadad326b500af192bc65b43dad11bb5c46d913b846eec64bb35432ce0d34439a08c21a508398216b0450d58453948ea065a8396a125ad1972126c1db53c6dc44bb112eccd8ca1a6a8cb5406e445b933454d18eaa6e045 ++
      wordBlock 18 5 0x2501e948785b5b95b5ad6d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible19Modes.m2566.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨241,
      wordBlock 18 60 0x95b5a64adb447a508614d7069aa8ebc660cdad99ab706b445ae7020cbd83ba18cbda348194a1a648599b2ab266ad402e6cabb35432ce0eea4534c19354675a8c21a6085ad346b862b441ae71a0e6a85394153c4635c1a52a32ae8ea065a8196b465ad49b0766c859b336b066b53c6e0cdbb336ed028ca1a5cd4af18ae4cd8eaa65cf498b32b106 ++
      wordBlock 18 3 0x2d70615b585b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible19Modes.m2566.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨242,
      wordBlock 18 60 0x8f0d452d616e4c69aa8da0652d6ad99832f60ed8452f01656c65ad8cbda3cd294bc252f69686e5a8b99b2a6a8b9b0b66cd2ac99ab500ae40abd12b43dad11bb5c46d903b644edd12b9b2ae9020cb3859a318d2065951a68a32ce8f3ca50839986ab511ae18835611a32a3a8196a066c1ab444eeccabb416b501b8476e5050e68ab106b5446e105 ++
      wordBlock 18 5 0x5b5b95b5a602db4c1ad716⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible19Modes.m2566.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨243,
      wordBlock 18 60 0x16e5069aa8da063af1948725c1c9aa0eb6660ee84595b19d2a302e8c8da628099b2a6a8b9b0b2b076ac91ab500af34ad11bb640ed913b846ee500b9b2aecd40cd3835910eea4675a1a68a508394b326a2cad446bcf2b840c35a114e5054f18ea0652d496b465ad496bc65af4988726cca9b332b066b444eeccabb330336614bd25cd4b540439a2 ++
      wordBlock 18 6 0x15d7867aa1ad2ee9039820c34f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible19Modes.m2566.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨244,
      wordBlock 18 60 0x9406e60adadbc630859a8aebc750d3c437a114d7069aa8ebc63c8598236b065ad1943ba1196b63ac9940ce66caad326b505ae40abc65af44ad4c9b5bc6d903b9b2a6085ac416e71a153c4635c1a52a52d496a125ad196b525af1972126c1d9b32ad113b7112e51dbb32aecccbb46835a914bd059938f0aa528498a12e5050e6885591b440ee105 ++
      wordBlock 18 2 0x175705b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible19Modes.m2566.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨245,
      wordBlock 18 60 0x16e5236818f216b6660cbd838d20ed8452f016348595b1765065ad1a56e32f68f34a5a8b96a3266ca9aa2eb266ad402b902af196bd12b43dad11bb49d2d711b640ed913b846ee6caba40ae91abb19432ce0e68055901658c65958f3ca5083ad446b86214e5068ca8ea065a84972126c859b236b066bb32aed1a94a12b501b9116628cac41ae045 ++
      wordBlock 18 6 0xb4c785b5b95b5a60adb5c5a6aab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible19Modes.m2566.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨246,
      wordBlock 18 60 0x95b5a64adaf3d437a114d705b941a6aa3af18f2166a83ad3c6b7010cbd8595b8cbda648599b2a6a8bac3dabcd2b446ed711b640ed913b846ee6cabb35432ce0d644675a8c21a5083b840c35a10e6a85394153c4694a8caba3a8196a065ad496bc65af49b0766c85b444ee0cdbb332eccd14bd064cd8ca1a5cd4b7352e4cd0e68855918eaa65cf4 ++
      wordBlock 18 1 0x5b5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible19Modes.m2566.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨247,
      wordBlock 18 60 0x980b63c359a8ac34f10de84535cad99832f60ee8465ad8cbda3cd2940ce601d99b2a6c2dac3dab266acc1ab505b5402d903b644ee6caba40832ce0d6443ba914d3065958cb3a52ccad346b862b9c6835a118d70694a94b525ad196b525af196bd26c1d9b32a6cccac19ad113bb32aecccbb416ed1a14bd0695a97352bc62b7352e5050e68ae105 ++
      wordBlock 18 5 0x2d70615b585b5c9406e56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible19Modes.m2566.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨248,
      wordBlock 18 60 0x980b63c359820e6aab16e4c694b8da06521c97072b666af416e7020ed84595b166486549196b6302e8c8da5280968725a8b9aa266a8b9b0b6b076af44ad11bb640ed913b744ae902ba468334e14d3059a38f0ca508398a22661aad446e71a0d584635c8ea065a339b072dc44bb416ed1a0cd985993948d2b501b41cee11db941439a2ac11ae105 ++
      wordBlock 18 2 0x15d786b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible19Modes.m2566.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨249,
      wordBlock 18 60 0x982b66a2baf1d434f116e5069aa8f216521c97072608dad99abc450ee84595b196b63236940ce66caac1dab246ad116d440b610ee6cabb196ecd40cd38659519d6a6085ad346bcf20d68439aa14e50635c1a52a322e94b525a8496b465ad496bd25c849aa126c1c9b32a6cccac19aec44bb32833660d6a452f4b41cee4450e6885591b410ee045 ++
      wordBlock 18 2 0x15d7a501b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible19Modes.m2566.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨250,
      wordBlock 18 60 0x95b5a6a2b0d6945b948ebc6b065ad3c6bd05b9c0832f60d6b45d941932465ad8cbda5a1bac3dab902af196bd12b43dad11bb640ed913b7192e902ba46832ce1668c65951a68a308698216b4d1b9c6839aa14e5054f18caba3a81968ce5a8496b465c849b06a6c859b336d113b8336eccd1664e328694a126284b9336e5050e68854d18eaa6e105 ++
      wordBlock 18 2 0x15b5a501b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible19Modes.m2566.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨251,
      wordBlock 18 60 0x14b5a3af19487252d69707260cdad99ab706b445832f60e348595b8cbda34818f0b23cad96872648599b2a6c2cac3dab500b610ee6caba40ae91a0cd3834d114d3059638c21a6085ad346b862af3cae043153c4635c1a32a32ae8ea065a3496a065ad196bc66c1d9b2166ccab53c6dc44b8336eccabb33433668ca1ae4cd15346b106b410ed4d1 ++
      wordBlock 18 8 0x15d7856d616d7264adb5c5a50869a8ac3766⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible19Modes.m2566.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨294,
      wordBlock 18 59 0x1ebabaf3d7575e7a90db07676649e24479235e843ac3dab266ad416d11bb5326dd12b9327515bd4a1b5364d52075712d640f60add9a276902da46b6b5c7a68ab4d1b9457534c6e6a9ba81769d1db93af40ad4f1b7112e0cdbb336ed1acdaa73766d444db0ae7610dd993b41cee4cdcca1b3366d8475b9a26eaa6b046b440ee105cc21b634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible19Modes.m2566.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨295,
      wordBlock 18 60 0xdad2f575e7a90ebc45b445b32a8d452f57066c1d9b1ad76641dd94ac99ab445af196bd12b49d2e4c8b9b2ae91abb19730adcdd3b515bd4d935712d82b7615bd92376902dad71bbac7618de862b5443534c761cdda7476e51e08dac19adc44bb32b3702cdd99b8427a109ea8cb91173306ccd9b5284d8a11b8627410eb106b81176085d8d33671a ++
      wordBlock 18 5 0x2d31e6d215e5adb447b595b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible19Modes.m2566.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨297,
      wordBlock 18 60 0xb447ad306d447abcf5d5c7ab4f1b445b5116d5c19b26676101dba179235e840ac3dab266b43dad2f4b94033481d4c1b5716d5d2760adda40b6b5c75645e9a2ad346e2ccce58b534cd5d65b06676a05db9176e52b066b8336ecccbb336ed02bb46b3761cdd8b67026c2b9bba17a10adcd4b93373306d9d29b9a26eea5e085ac41ad4d1cc41b6085 ++
      wordBlock 18 2 0xb4c79e4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible19Modes.m2566.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨301,
      wordBlock 18 60 0xaf116e518d5c1b5b136c999d99077651e48d7aa2eb266af196d11bb644ee244b9322e6caba46b30adccd8334a9cdc5b3b61d456f5716d644f60add9237691a7a18ab511d4a31b0666ea05da7476e51e08dac19ad113b7112eccabb40b3706cdd8767027620de8427aa32b501af18ae445ccc1b5284d5c45b8626eaa6d511b71d2e045cc41b5103 ++
      wordBlock 18 2 0x7aa0dec8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible19Modes.m2566.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨302,
      wordBlock 18 54 0xacbdad6d6d656deaabaf3d5b5a16e649e48d7a20eb0f6b644eecd5d456f5286d4d935913d82b7615bd9217695adad71d5917a68ab511b8b33534c6e6a9db9176e52d113b53c6e0cdbb332eccdcda1b36aecdd873762d444db0ae6ee85d883ad406d501b7352e4cdcca1b674a6c219b9a278216d103cc21b634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible19Modes.m2566.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨304,
      wordBlock 18 60 0xaf41732a8d4d73614b6d205bdaa74911d992786b5e2447a20de9927aa2eb076ac99abd12b446edd12b891334a9ced87515bd4c035364d5d275903d644f6749da40b6b4c7a68ab511ccd39b9aa6ea05da7376e4edc44b9476ed02bb4773166cdaa73701cdd9b5113d8d71d8837664eb501b41cee505ccd9b57116c119b9a2b440ed511b71d2e105 ++
      wordBlock 18 9 0x368ab6f695e5ad7b6b6b276d82adebabd5d79e888⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible19Modes.m2566.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨308,
      wordBlock 18 60 0x9a8ac35a516e4c694b1a6aa36868ebc6521c94b5a5c1c0cbd8595b8d2065a1cccd935286d5a275903d82b7648dd94176712da46834d114d3065951a68a32ce9986a6a2c0e6aa3a81968d25a8196b465af1988726c1c9b0766c859b3373166ccabb3686cdc0b3766d444f67020cd985993193363c2a948d33286ccd9854d118d333086d440f634c ++
      wordBlock 18 3 0x6bab95a1a56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible19Modes.m2566.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨309,
      wordBlock 18 60 0x14bc058d21656c59901765065ad19b286b4c8cbda3cad8f34a5280968725a8c99216648d99b2a6a1b9b2b73364cdc5b3902d456f5364d5c4b60add856f648dd9c4b69020e6805590196563aac8f3ca528cd441853941a32a322e968ce5a8497212621c9aa126c1c9b32b3166cdc1b3766d823767020cd9a6284ccc1b3366d4a12628ccc41b634c ++
      wordBlock 18 13 0x6b4b8dbda56d6cd2166a2bd544035a516e523c859487357060cbd835ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible19Modes.m2566.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨310,
      wordBlock 18 60 0x1a52e3af18f2166a83d6c4c32f615bc4595b1765065ad1a56232f68eb2652f696a3264859a8666a8b9b2b73360ced87515bd640f5913d856f6485d923434d10e680596319657528cd54475759d9d64356114e523a8196a0e5ad196bc65c849b0766c849b2166ccdcdaa73701cdd8751131933632869aa333286d4a1054d198a333086d440f6085 ++
      wordBlock 18 7 0x2521e95a186b4b95b5b69030d3c45b94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible19Modes.m2566.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨311,
      wordBlock 18 60 0x95a1a56d6992b7511e0d3c4535c16e5069aa8ebc63c85d445b57060cbd858d08cbda3cd294a1a52f095b46601d9921666cad4c1b5716d82b76364d9217648d0d64469a20d68439aa18d70694a8caba3a8194b525a8196b526c859b33732aecdabb3706cdd873762d5a07608dd9c0864cd8ca1a52f4973533306d9d2839a2156463aa998b333106 ++
      wordBlock 18 1 0x67aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible19Modes.m2566.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨312,
      wordBlock 18 60 0xcbd83da21664865481952465ad19b2869588ca0232f68d2a652f6952065a1b96a265cd299b2a6a899aa2e6c2d9b34b3360cd2a73501cdc5b3b61d456f5300d4c1b5716d5d275903d8c036902da46832ce1534065958f3ca62c89986b57590d58468ca8ea065a3396a065a839b06b3706cdd875113d9c085993ccc1b57110e68b3106d440f6105 ++
      wordBlock 18 12 0x1aeac67aa0f6946b4b95b5b60ab8f0d66aabd5c7a368194b4252d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible19Modes.m2566.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨313,
      wordBlock 18 60 0xd3c45b941a6aa36818ebc6521c97073535c0f688595b1ad72528095206628099b2a6a1b9aa2e6c2ccdd3b3b61d4c035501d640f5913d856f63000cd3835911658c69a28f3ca6a2cccd3b534cd544761030d68439aa14e5054f11a52a322e8ea0652d496a0e5ad49b0726cca9b3333166cdaa73701cdd9b51130cd9a52f4973526accd9d2b5103 ++
      wordBlock 18 9 0x2561e0ebc467aa1ad2c6daa8c0db60abda40e6aab⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible19Modes.m2566.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨314,
      wordBlock 18 60 0xd3c4535c16e5069aa8ebc63c85cd587535c196b632809923666ca9a86f30adcca03511bd4a035749d640f60add92376b5c0d6443ba91668c65958f3ca661a9aab33105d4d3357590d6845394153c4635c1a52a52d496a125ad196b525af4972126c1a9b2166cca9b3333702cdd873762d444f608dd9c0859938f0ab6284d9d2839a21564662cc ++
      wordBlock 18 9 0x230351aeac3af11757236f1cd417591b8f0d66a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible19Modes.m2566.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨315,
      wordBlock 18 60 0xd5c7a3c85d6c4c32f60ce8035a8163485d94196b469588cbda34818f2b63cd294bda5a8c9921666ca9aa2e6cadccd833716ced87515bd5c5b5749d640f5913d82b7615bd9217648dda40b691a1564065958f3cb528cd5d64356114e5068ca8ea065a84972126c85cdaa73706cdd87608dd9c0a62849aa333306d4a123aa998a333106d440f628c ++
      wordBlock 18 3 0x6b4b8dbda56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible19Modes.m2566.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2566 : BetaIrreducible19Modes.m2566.Ranked models[3]! BetaPrefixes.p331 86 116 :=
  (((((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible19Rows13
