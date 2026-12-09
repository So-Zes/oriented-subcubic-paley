module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows8

def input0 : Chunk := ⟨215,
      wordBlock 18 60 0xbb63537514f68956d15606d66ca5a161b0766e201b9926ea25bb617640dda5c76a25e8807a262b076ad206b4c9af192d076b446ed4c9b7652e48db9402e58d4e38958236e181e9a2b840d36664dd053761560cd6d445b531b0666ea05da7476e51e08d78635e98aac39ab4e1af40aec5cbb32aed02bb42aed1a55d45595357551e085b440ed4d1 ++
      wordBlock 18 12 0xb41793c355597967025b4096d8d6ed06b0d6ad182d0d6b51c2e18d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m1116.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨216,
      wordBlock 18 60 0x5a52ee18d55d25581b59b2968405b0b5bb6176a85e0ad786b5e880ad206d11bb5206d4c9b7192dd94b846ee485b9616e58dbb192ed2a4e389671a6c615b8a0ad346d046b544136464d999366e4dd855c446c199b9aa76911db9478636b0e6ad386d113b711157515604d5d546c1b9b9826ea85e9827a669eb8c7ae71b9a26eaa5e085ac11ad4d1 ++
      wordBlock 18 2 0x4f696b585⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m1116.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨217,
      wordBlock 18 60 0x6ed05e9aaad3c6e10b5595959135656d670a5a309b076786b5e8987a409ea997ad32b0f6ad206bda2af6aad11bb5402e11bb942157596e281d1437a689ebacad346d0c6b5442e1854d91936664d9b95d445b5116d4c6c199da4476951da7478236b066b444edc44bb30aed0a6c1b9baa17a60ab4c1b44cd5c746eaa5e08578616b0c6b5346dc74 ++
      wordBlock 18 2 0x559195d5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m1116.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨218,
      wordBlock 18 60 0xb435ad4b1b86353636558d957495656d66ca5a50db9926ed85d0337640dda8976e31e8807a261e9027a469eba4ac3dab4a9ad402bcd2b43dad11bb5326d500b7652e500bb34aece24e389671a6c215d143b840d362e4dd0558335b0356d446ea05da8176e51e08d78635e98aac39ab4e1bb42957515650d5d54ad3a5b9a26eaa5e085b440ed4d1 ++
      wordBlock 18 10 0xad2c556d676c6ee42d4f0d567025b409b1a56eac6b4f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m1116.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨219,
      wordBlock 18 59 0x2e12bb94a2b056b863536764f591581b5640d681b5a30969025b0b5b0766ed85e1ad7a101e9027a469eba4ac3dab528b446ed500b846ee440bb4a938e259c69ebacad346bd32b431ad510b840d362e4d91937615b531da4476951e18d7a62ab0e6b444ed4f1b7112ecc2bb32957515604d5d547ae31eb9cad306d133b7151b0466e68ad4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m1116.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨220,
      wordBlock 18 60 0x4f09556165606d681b5a1616c155b0956c2d6c1d9b992740cdd90376a25db9c786b5e8807a261e9027a649ea647aa25eb4cac0bab076ad206b500af192d033b446edd94b8676e485b9402e508bb191582359c69b8607450debacb5442e1034d89937414dd85597357511b0666ea05da8176e51e08daf40ad113bb172ed0a5604ebd2a575d2dc74 ++
      wordBlock 18 9 0x2b425b96b53c3555979694b5b429bb417a6aae10b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m1116.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨221,
      wordBlock 18 60 0x5a52de9aab51c2dd84b8635581b5656d66ca59e29b0766ed85d03376201da5c76a85e01d782b5e1ad7a161e880ad1a2b481af6aad4c9b7652e485b9616ec644e38958236c615e9a2b411ae1854d91936664dd855833571116c1d5b1116d4c6ea05da7476e11db9478636b066ad386dc44bb32957515654db06e6ea85e9826e689baa978216d4d1 ++
      wordBlock 18 3 0x2d05ebb2b53c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m1116.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨222,
      wordBlock 18 60 0x6eac6d4b1b803536364f689561655bc5581b59b296c15786b5ea89ac3dab481af44ad0f6b446ed4c9b7652e19db9216e4c9b9616ec64bb44aed2a4e181671a6c615b8a07a689ebacaf3cad046b544136464d9995833571116c0d5b075b06676911dab176e51e08d7a912b066b444edc445604db06e6e609baa17a609eb9cad3a5b0466e689e185 ++
      wordBlock 18 4 0xad2c556c9ad615680b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m1116.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨223,
      wordBlock 18 60 0x59c09680b5b409bab1b8036ec8d4f591581b5644d66ca5a309695b6c1d9bb6176101da5c78075e0ad7a409ea647aa26bc64af44ad500b8076e440bb192ecea55d6567596e181d046ad346bd32b431ae1034d899362e4d9193761560cd59735b035b06676911da54769d1dab1b444edc44bb30aecca57152b0eead305b0466eaa6b0c6b5346dc74 ++
      wordBlock 18 5 0x1682b7a02eb4b14f0d55d5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m1116.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨238,
      wordBlock 18 60 0xad182d013b7172e08dbb23432660cbd839921532459131656c6364196b4695b8ed863c259688e5d949a82e6a899ad726b9c9b0566cad9b3aab0f6ad2a6b4c9af192bd12b41dad11bb7192e01db9036e4c9bb192ed120cb38596319656320e975d2bcf20d58438ea14e5059731967468ca8cbba5a1396ac66c0d9b32ab066b444ed4f18c89a3aa9 ++
      wordBlock 18 19 0x34b0af2d6539cad0965b5c9ad6ed05eb84ae3cb594b3a6a2b0d5c4539c163c863ac1a3aa3af194e52639c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m1116.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨239,
      wordBlock 18 60 0x1656c63a41921465ad1a348695b8cbda3c258f2b652c694bda5a1b9a86e6a5c9ad726cad9b34ab0f6ad1a2b481ad2a6bdaab7192e01db9102ec6cbb34834d11658c69a2975d2b4d1af4cad0c6b5442e103b8614557118d725a3396a065af19b216dc44bb17034c10e308537414e1065851a30869828cb1a3aa1ac1bab4c1b44ceb046b440ed4d1 ++
      wordBlock 18 11 0x3480192b65b5caf696ecad94b5ad0d6b717032660cbd85913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible4Modes.m1116.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨240,
      wordBlock 18 60 0xc91832f61656c63a41921465ad1a50c695b8c8da32668f296523694a0252f694e125a0b96a666a0b9ab26b0f6ad1a2b481ad2a6bda2b40ced0f6b5102d4c9b7192e40db9102e4c9bb192ec6cbb3a8534c1a68a3cf298a22d046b840c54f11a32a32ee96ac66c8d9b276dc440d3a435410e60853441650c63848ea86b4e9af3a839a2ac11ad103 ++
      wordBlock 18 11 0x252980d200591b96d72bda594b3a6a2b8ebc65b84b842eec9d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible4Modes.m1116.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨241,
      wordBlock 18 60 0x8eac65b94b435ae08dbb63452441640c59131a64a32368cbda52c6975526a0bac3dadd94b9036e440bb152ecd2bb38aecea1658c65951a38869a298e32d0c6b840c35611a328698a8c8ba5ab196b065ad19b2366cc2ac39abd02b444ed4f1bb32832e60d30434e90e30859531963632c68cb9a3ae18f38adc540e688555118d323aa9ac11ad103 ++
      wordBlock 18 4 0x9ad2ebda59a8ac68ea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible4Modes.m1116.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨242,
      wordBlock 18 60 0xbb23432460cbd859031644c595b1921465ad1a50e32f68ea2652c694bda5a1b989126a899b0b6b02ead4a2bcd2b43dadd94b8076e508bb152ed2a0d344534c8f3ca6288ad346bd32b431ae0850e6a8539418e70659d8eb065a1396a065ad196bc66c8d9b2766cc2b444eed1a0cb18354115504594318d1068c21a66a32c6ad306b046b5346dc74 ++
      wordBlock 18 10 0xc9d8348096d72e42d9a8ac694b8ebc63c85b435ae10b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible4Modes.m1116.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨243,
      wordBlock 18 60 0xb417a3c85b435ae10bbb63459031656c64851a50e32368f0963da29686e5d549765262809a86e6b8cac1dab481ad326bcd2b40ced4c9b7652e01db921432ce0d544538c1a38a32ce98e32b4d1b8216e10318d7068ca1a62a3a81968ce5a819b2166c8dad386ec5cbb32aed1a0cb98354114d1053741650c59531963632268eb863ce2b440ed4d1 ++
      wordBlock 18 5 0x2525c0c9d8591b9ad2ebda5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible4Modes.m1116.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨244,
      wordBlock 18 60 0x9a8ac539c8f2165394b435832660d61459131921465ad8f2965384975526cadad206d11bb5102d4c9b7192dd94b8076e440bb192ec6c14e3059631a38a32ce98e32d046b821435610e6a8535418e70659d1a328698a8ea065a1396a065ad19b0766ccaac19ab4e1bb112ecca0cb9839821654c69821a66a32e68eb86b06e0e388634cac11ad4d1 ++
      wordBlock 18 3 0x2bda5b90b6e4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible4Modes.m1116.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨245,
      wordBlock 18 60 0xaf694694b8ebc652d696952d0d6b842c32660cbd859131656c64851923465ad1a46a32f68f2b6538496a266cadac3dab468b446ee440b9236ec64bb1b2ecd20d344534c1a68a3cf298a22b4d1b431839aa18d725ac196b465af19b2166c8d9b276b066b444eecc2bb42832c60d50453841550459431961468c28ea86b4c1b715039a2ac11ad4d1 ++
      wordBlock 18 3 0x348096d726b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible4Modes.m1116.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨246,
      wordBlock 18 60 0xaf6966a2b1a3aa3ab18f216539496e52d0d6b842eed8d1656c64851a50e32368cbda52f6975525d9498a026a0bac3dab481ad326b500b7652e09db9034538c1965468e21a68a32ce98e32bcf2b840c68ca8ea065a3396a065ad19b2166c8d9b276b0e6af40ad4f10cb9834e90d50453441650c59538eb863ce28f3aab0ee0e688638c8eaa6d103 ++
      wordBlock 18 2 0x1646e6b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible4Modes.m1116.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨247,
      wordBlock 18 60 0xaf696e12bb90b66a2b14e72d0d60c91865ad94b1a5a1b975526b4c9b0b6b076ac3dabcd2b446ed4c9b7652e01db9102ed2a0d544538c1658c65951a68a32ce98e32b4d1b431ae1030d58439aa18e70659d1a328698a96b065af19b30a6ccaaf40ad113bb112ed1a0cb9834c11654c658d8cb1a32e68eb863ce2ad306d133b5306dc5415544634c ++
      wordBlock 18 2 0xc9da3da5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible4Modes.m1116.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨248,
      wordBlock 18 60 0xbb23435ad0e64859031644c595b166486485196b469021a50c695b8c8da3a898ed863c2d8f6aa52749686e5a899765262809a86e6a899b0b6b02eac1dab481ad4a2bc64af44ad033b41dad11bb8676ec64bb4a8534c975d26288b5442e0850e6a8539418e723a81968ce5a819b2366c9dac198354114d1055411650c63441a66a3226b440edc74 ++
      wordBlock 18 20 0x94e72dd0a0c9d834808f64a5b5cb417ae42d8f0d66a2bac214357118eb0694b8f2165394ad182d013b7172e10b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible4Modes.m1116.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨249,
      wordBlock 18 60 0xaf6963c8596e12d0d6b7172dd840c91835851656c6485196b63ca594a025a1b975525d949b2b6b076ad102b481ad326d076b5102d4c9b7652e440b9326ec6c0cb38538c1658c65951a38869a298e32b4d1b411ae0850e6a855711a32a3a81968ce5ad19b216ec5cbb32832e614e10595319614658d1a60a32268ea863ae18f38ab06e0e38ad4d1 ++
      wordBlock 18 2 0x96d726b4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible4Modes.m1116.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨250,
      wordBlock 18 60 0xb404ee08d0c91832660cbd835851644c6485196b632368c99a3ac994bda53849682e6a0b9ab266b9cac3dab468ad206bd12b43dad11bb7652e01db9036e440bb1b2ecea1a68a3cf298a22d046b5442e08514e5054f118e70659d1a32a32ee9684e5a8196ac66ccab444ed4f1b7112ec44bb46834e914e1065851a608699a8ea863cea0e68ab046 ++
      wordBlock 18 5 0x3480af6966a2b14e723af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible4Modes.m1116.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨251,
      wordBlock 18 60 0xc99832f614b1853641644c595b18d90648d1a34a32368ed863c258f34a52c69686e6a0b9aa266b5c9b2b6b076ac3dabc64b9102e500bb44834d11658e320e975d26288af4cad0c6b5442e1030d58438ea155c4635c1a32a32ee96b065ad196bc66c1d9b30ab066af40adc44bb112ec5cbb32832c60d3063ceaad306b4e9b44cc54d18eaa6d103 ++
      wordBlock 18 11 0x2bcb50d10064ad96d726a2b1a3aa52d6b435adc5cb8236e458⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible4Modes.m1116.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨294,
      wordBlock 18 60 0xcc09b5310d4d71b0766ed85d81376971da6476e71e1ad7a161e9927a991ea89ac3dab4c9af192bd12b43dad11bb5326dc64b7652e40db9326eceabb44aed2acc3bb36b1cdc4b3771d456f52b0d4d935689d5c4b60add846f6689d9b2b67126e181ebacaf3cad510d8a21b0666e6a9da7476e51e08db444eec5cbb32b36a9cdd87608dd8d72dc74 ++
      wordBlock 18 15 0x1e80bad09752167646dd95bb92b6e5adcc9db32f67608ee415cc839e9aaad182b4f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible4Modes.m1116.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨295,
      wordBlock 18 60 0xb7613535cd9b09bb6176971e1adac3dabdaab9216e585bb1b33266cca8332c6cddc7515bd4c035330d4d9356d1d82b7615bd8d9367126e281e9a27a9b2b4d1af4cad0c6b5441b0666e6a9da4476951da747ae12b066b444edc44bb172ecc2cda0736a9d444f635cd9c09b9826ea85e9827a972b4c1b44cedc54d4dd357716c119e185ac31b6085 ++
      wordBlock 18 6 0x7686eecadbb6b752c67a6aab4f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible4Modes.m1116.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨297,
      wordBlock 18 58 0xd4b1ab4f1bb23766c26c1d9bb617654eb0f6b7652e48db9636ec54cc3bb3246ccb1b32e6cdac73712d49135274d4c0360add8c0366cad9c49e9a2b431ae103d8a21da4476951db9478635e98a7a912b0e6ad386bd02b444edc44bb30aeccabb40b3761d454f5354d823767027ae32b4c1af38abcead5ac5b0466e689baa9b53475103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible4Modes.m1116.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨301,
      wordBlock 18 57 0x1bb417a6aab4f1b7613535cd9b09e1ad7ad72b0f6af68abdaab446eec64cc99b32c6d456f5244d5bc75749d82b5e9a27aeb2b4d1af3cb534cd5d6763086c199da5476a05db84b444eecc2bb40aed0abb46b3681cda873741d5a05b06e6ea85e982ad306d133b71535344d8277670a6c119b9a26eaa5e185ac31ad4d1d450f6085⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible4Modes.m1116.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨302,
      wordBlock 18 60 0xb90b756d66c695bab1ad3c730e6d442f535c6ed85d0337640dd9437ae92b0f6ad206b4a9b43dad11bb7652e48db9402e58dccb9b36b1d456f52b0d4c035364d5a2760add8d9366caaf3cb3085d4d335699d850f63086ea05dab176e51e18dac39ab4e1b53c6eccabb40aed0abb46b3741d454f5354d9c09e09d7ae32b4e9af3a9b9a278216d103 ++
      wordBlock 18 2 0x76c6de943⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible4Modes.m1116.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨304,
      wordBlock 18 60 0x6ed05e9aacc09b3666d4d71b0766ed85d8137640dd94376971e1ad7ad32bc64b446edd94b9402e508bb4ab302ecca033771d456f5280d5d25b0856e182d510cc217534cd5d6761436e6a9ba81769d1da8176e51e08dac19ad113bb40aed0abb46b3681cdcab3741cdd87608dd9c09e19d7a66abd2ad45cf5344d4dd3609dd9c2b5143d8d33671a ++
      wordBlock 18 4 0xad096dd0a7a50eec2d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible4Modes.m1116.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨308,
      wordBlock 18 60 0x94e533066d458f5310d4d73600dd9ca832f60e64854c91644c595b1664864c9196b4695b8f0965a0b9686e5a2396a265ac99a86e6a899ad726b9c9b0566cad9b3ab3364cda2736b1cdc4b3771d446f515bd5a2760add8d936689d9c4a320e8f3cb5759d9d6432ee0d58438ea14e50659d1a32a5a139b0373761d444f608d8c89b51738eaa63ae9 ++
      wordBlock 18 10 0xd485a5b5ccc2d75616d59da3c359a8ac357114e7068ea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible4Modes.m1116.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span1116 : BetaIrreducible4Modes.m1116.Ranked models[3]! BetaPrefixes.p331 79 109 :=
  (((((ModeRow.Ranked.leaf (j:=79) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=80) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=81) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=82) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=83) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=84) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=85) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=86) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=87) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=88) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible4Rows8
