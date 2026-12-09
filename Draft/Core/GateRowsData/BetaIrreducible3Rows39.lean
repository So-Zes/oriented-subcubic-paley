module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows39

def input0 : Chunk := ⟨239,
      wordBlock 18 58 0x16cce30adaf6b6d8d2ba162b86016bc45b841ae1232a894b5835ad1640c695b1ad7232a08f296537497152601d9ad72b4a9af6aad0f6b49d2d913b9102e8c28c31a5c74975d26085b431ae103155c45973968ce5a8196b466c85ac19aec44bb172ecc20cb1853741961468c28c89a32c6ac1bad4c10e68854d18eaa6b046b5346dc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m3060.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨240,
      wordBlock 18 60 0x19422b86016bc45b841ae12b8eaba32aec0d14bd8590319234691a1a56e32a0940ce52b094bda53449827666ca9a82eb266ad102b468af68ad0f6b4912d6f1b9036e4c9b96165cf298216628898d32d0460cbb839aa153c4635c1a32a322e968ce5a819b2166c9d9b32ab066af40adc44bb112ed0a0d3a435411650e3aa1ac1b839a28eaa6b046 ++
      wordBlock 18 2 0x16c0ed8f2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m3060.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨241,
      wordBlock 18 58 0x194005b9494d52608dbb034591319e286b8c8f2b6503394bda6b4cb43dad244ba3083ae98c31a634c98e32b8e2b431ad5100d384356114e50698a8c8ba32ee8f30a5ab196b065ad19b2366cc2ac39abd02bb112ecca0cb9834e90e30859531963468c28cb1a3ce28f3aab0eead306d133b715039a215344555118e323aa9ac11adc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m3060.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨242,
      wordBlock 18 60 0x9435ad8f21942256f6af0b6d850b634ae8400eb0459338db1835ad14bd859031644c64851ae7252f6982766a899ad32b02ead4a2b8c2b43dad274b807630c6971d2608598d32e103b9c685394153c4635c18e70659d8c8ba3a819684e5ad19b0766c8d9b30abd02bb112ed1a0cb1834c10d50459431a308699a8cb1ad133b715054d1b5346dc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m3060.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨243,
      wordBlock 18 60 0xba1605b9496d52d0d6ba32aec1d0eb8459031a4686b8c8d2065033949d2534494dd25d94982766b4c9ad726b8cad402d033b41dad274b8076e6caba46a5c7498216634c98e32b8e2b840c34e114e5059731a62a3a81968ce5a8196b466c859b236b066ad386bd02bb172ed1a0d50453441963632268cb9a3ce20e38854d118e32d103b5346dc74 ++
      wordBlock 18 2 0x19402bc25⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m3060.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨244,
      wordBlock 18 56 0x9454e6b4bb604ee8408c39a32a80d6143ae10ed846b8c1ae72328094a025d5497652601d99b2ab468b4912d440b8076e44098216634c98e32b8e2b411ae085b9c6834e10e6a8659d1a32a322e96a065ad19b0766c85ac19ab4e1b7112ec44bb32aed1a0cb98398219614658d1a66a3aa1ac1b838e215344634c8eaa6d4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m3060.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨245,
      wordBlock 18 53 0x2d8f219422d850b634ae84016bc45b840d6b459031a468695b1ad7232668d2a63cad94bda609dac99ab8c2af6aad0f6b49d230c6971d2608598a22634cb5442e71a0e6aa3cc296a065ad196bc66c8d9b2766cc2ac19ad4f1bb11032c60d30435411a30a3aa1ac1badc540e68854d18eaa6b046b5346dc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m3060.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨246,
      wordBlock 18 60 0xb60cc6500ae3aae00dba32aec0d0ed8459031a408691a1a56c6b8c8f0b6503394bda5344976526b5cad2a6d033b640ee09db9036e508ba4683ae9973ca608598d32b8e2b9c6834e114e50698a8cbba3a81968ce5ab196b466c85bb40aed0a0cb9834e91650c658d8cb9a3ae18f38ab0eead3a6bce2af3a839a215344634c18e323aa9b440ed4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m3060.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨247,
      wordBlock 18 58 0xb6142e8408c39a53540eb8452f61ae306b9c8c0ba52f69a86e6b4cac0bad0f6b4912e01db846e30c6971d2634c98e32b8e2b840ee71a0d58439aa14e50639c19674698a8c8ba5a1396b065ad196bc66c1d9b30abd02b444eec44bb32832c60d30438c215304595319634699a8eb863ce2af38ad133b5306dc540e388634cac11ab0c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m3060.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨248,
      wordBlock 18 60 0x9450eb86016e50690a1a52e5b74b404eec1dbb23435ad15dc459031ad306b9c8d2063c25949d2528094dd2548197652609d9aa266b4c9ad726b9cac0bab266ad402bc64b41dad913b8076e485b9420679a971d25d7498216628898d32d510b840c39aa14e50597318e70659d8c8ba3a819684e5a3396a066c859b236b066af40853441a66adc74 ++
      wordBlock 18 10 0x16c0c35000d4a065089ad6ebc2db604ee8580eeb05510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m3060.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨249,
      wordBlock 18 54 0xba1605ad18caa2e8ca0d61435ad0eb846b8c94dd25384975526b5cad1a2b4a9af6aad076b5102dd94b8076e440b9b2a608598d32b8e2b411ae1850e6a859731a62a3a81968ce5ad19b0766c859b32ab0e6bb112ec5cbb32832e60e60865851963469828c89a32e68ea863ce20e38854d18eaa6b046b5346dc74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m3060.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨250,
      wordBlock 18 57 0x2d8f2943d855108c216b86016bc45b8416e52b8eaba32aec0d14bd85913192346b9c8c3ba32a08f29652b094bda5d9498a02b440b43dad244b8076e40db9236e4c90eba4679a973ca608598a22e71a0cbb8639c1967468ca8ea065a8196ac66c0d9b0766c85ac19ad113b7112ec44bb32aed1a0d3a465858f3a839a28eaa6b046⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m3060.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨251,
      wordBlock 18 60 0xba1603ac1164cc5af18dbba52d696dd2e8ca1644c648d1ad72503394dd25c54980766a1b9ad72b8c2b43dad244b644ee48db9b283ae98c31a5d7498a22d510b840c32ee0d58438ea155c4597318d7068ca8c8ba32ee8f30a5ab196b065ad19b0366c8dbb112ec5cbb32832c60d30434e914dd068c28c89ab0eead306bceab71523aa9ac11ad4d1 ++
      wordBlock 18 3 0x5b1316ccc6500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m3060.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨294,
      wordBlock 18 60 0x745cdd2747604dd91376649dd9479235e8587a46ab266ad4a2d0f6b49d2d913b7652e11bb8676e40db9236e4c9b9b2b30eecc89b3266ccd9334a9ced875274d4ac35913d8077615bd9b2b691adad71b860b5442e71ad8a21b0666e6a9da7476ac5db94b444eec5cbb32b36a9cdd875113d8235e19d7a66ab0eead3a75173d4dd1baa9b71d3671a ++
      wordBlock 18 7 0x1bdadb5bdb6b5b7b676b72ad6dd1b1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m3060.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨295,
      wordBlock 18 60 0xac696b5adaf6b6d6f67b616e702cdb1b5a81745cdd85078075e858ac99ab468ad2a6d274b5bc6e585cca833364d49d35280d5b475913d856f6280d8c036485dad71b8a074119dc74b74cae185cc31b3aa96c199da54769d1ea44b53c6ec44bb17336a1cdd8767026c1b9b9826ea85e982ac1bad133d45cf537478616b046b440ed4d1b71d36085⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m3060.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨297,
      wordBlock 18 55 0x1ed8dbb2375ab1d6d51d95377651e58d7a101e902ad2a6d274b640ee500b9636e6caccb9b3b61d49d352b0d4cc35903d644f6300d9237690274119e38cb5442e103cc31b3aa9d8a21da4476951da7476e51e18d7a62ab0e6ad386d113bb30b36a9d454f53547ae32b4c1ad3a6bce2b530756b16c119b9a2ac11b634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m3060.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨301,
      wordBlock 18 56 0x7a56ed6f6dad6ded85adc09d07676141e48d7a102b266b644ee11bb9422e585cc2b732a0d4a035330d9235b8a07450ddc74b5442e185b9c6b30c6ceaa5b0666e6a9da54769d1e08dac19ad4f1bb40b36a1cdaa75113d8d71b06e6e609e982ac1bab4c1b44cf5344d8275baa978215e185ac11ab0c6b5346dc74d450f634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m3060.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨302,
      wordBlock 18 57 0x1e95baf2b5e1436c695ed8d7650dd95377651e48d7a262b4a9b640ee500b9422e70aba46b30adccb9b3300d40cf52b0d4c035903d654f63006c215d14378e32e103cc2173aa9d850dda8176ac5db9478235e18d7a62ab0e6ad386d4f1bb40b36a9cdd075354d5a07608dd8d72b0eead3a7609d6e689baa9b440ed4d1d440f5143⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m3060.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨304,
      wordBlock 18 60 0xdad6de1437b676b702adcab5b436c6b5d17376649dd947a161e8987ad32b02eac99ab500ad4a2d033b49d2d903b8676e500b9c2b3b61d49d35280d4c035541d644f5943d8c03648ddad71b0856e182d510b840ee71acc21761436e6a9ba81769d1da8176e51e08dac19aed02cdd07376178275e99a7a9735173d4d135374d5dc6d103d440f634c ++
      wordBlock 18 2 0x6f6b6b1ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m3060.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨308,
      wordBlock 18 60 0xcc8bb362ece4ab5b13d6dd03daa14bd859131923464c91a56c6b5c8c0ba34e98f2b6503394ac256f19923666ca9ab266b9ccc0bb30eecc89b3266d4ac35913d846f648dd9b2b691adad703ae9175d0679a971d26288d8a2367590cbb835610e3a85394153c4597318e70659d8c8ba5a13968ce6c0dcdcab3761d444c34e9d45cf53748eaa7671a ++
      wordBlock 18 6 0xf6b66b5b1b3286d9d8daa65394⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m3060.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨309,
      wordBlock 18 60 0x8c09a32a8cc9b835ad0f6a852f619214695b1ad723cad8f6aa523694e125c549807663849a86e6a5c9ad7330adcc89b3300d4c035330d640f5913d856f6300d92176902175d254d1971d36103d9d6454f1165ce3cc2968ce5a8196b473681cda873761d444f67020cb1834c10e30853841961468c28c89a3aa1d44cf53740e68854d18eaa76085 ++
      wordBlock 18 4 0xf6b633a4da56c6d85⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m3060.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨310,
      wordBlock 18 60 0x8ce906cca1b617322ecd8b83da214bd856f11a56c6b4c8c0ba32668ca823daa940ce523694ac252f694e126a0bcd50752b0d4c035943d856f6485da40b691a973ca608598a233085d8c2032ee0e3a854f11a32a3a81968ce5ab19b0366c859b2366c9dcdaa73702cdd0434e90d504534414e10594318e106585d4d13609dd9c2839a218d335103 ++
      wordBlock 18 1 0x3dad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m3060.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨311,
      wordBlock 18 56 0x94e525b94cd8bb59330c9183da214b185d9419e2a302e8f2b65033948da52b0976526a0b9ae33302eccc035300d4cc35953d9237690298e333aa9d840f62880d38435610e3a8698a8cbba5ab196b065ad19b23736a9cdc0b3761d454c32c60cb9834e91530459531963632c68cb9a3ce28f3ab56b10e68854d18eaa7634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m3060.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨312,
      wordBlock 18 60 0x18c206b441b3086d9d94e5035ad0f6a852f61644c648d1a56c6b4c8c0ba3daa94a0252f697652609d9a86e6a899ae733541d49d35913d650f6485d9237690219e6a5cf2982166288cc2176143d8c205394153c4639c19676322e8ea063ac18f30a5a1396bc66c8d9b30b3702cdcab5113d8d7367020cb1834c10d5075133d4d136344d8d33671a ++
      wordBlock 18 3 0x233ac95bdb56f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m3060.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨313,
      wordBlock 18 56 0xd4003da514c00550095b583ae1176506b8c8ca025033948da609d9a86e6a999ae335274d640f5953da40b691adad705d74971d2638ccc217630814e505571165ce3a81968ce5a819b0766c85cdc0b3741cdd875153d4d53608d0cb9835411650c59531963632268eb875173d4dd35751d5dc7609d15344634c18e335103⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m3060.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨314,
      wordBlock 18 55 0x3322ecd8bb392ad8c603b610f6883daa1765232a08f6aa53849807664859ad33302ecd2a75280d654f601dd9b2b691a95346608598e33308514d50539418e70659d8c8ba3a819684e5ad19b0766c859b32b3681cdaa75113d4d5032e614e10595319614658d1a608699a8cb9a3aa18f38b57510e38a3aa9d8d33671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m3060.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨315,
      wordBlock 18 59 0x233ac0f6b630ad8ce906d859823759330d6b43daa149d052f615bc459131ad306b5c8c99a32a08d2a63da294a0252f6982775330d644f5943d856f6485d92376902da46a5c74982166288ceaa763080e6aa3ac196a065ad196bc66c8d9b27736a1cdaa73702cdd0751130cb1834c10d5045384196163aa1d4d13609d15344634c8eaa7671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m3060.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨316,
      wordBlock 18 58 0x194006d8dcd8b83cea0f68852f617650695b8c0ba32808f0b65033948da52b0976526b8cd654f6485da40b691a98216638cceaa75551d8c2032ee0d38438ea14e50635c1a62a32ee8ea065a3396a065ad19b2166c8d9b27736a9cdc0b3741cdd8751530cb9834e90d50455411650c5953196363ae1d4d13609dd8d1054d118e33671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m3060.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨317,
      wordBlock 18 60 0x9404e539498e73362e0f688524414b1852f617652302e8f0b63daa94bda5d5497652601d9ad326b8c9ae735274d4cc35903d654f611bd8c0366cada40a638ccc11b30c6d554761030d58454f119674698a8c8ba3cc29684e5ac19b0766ccacdc0b372acdd8751130cb1832e60d30459531963468c21a66a32c68eb863ce20e3885551d8d33671a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m3060.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨318,
      wordBlock 18 60 0x1544063081b676539497512649d0d6b43daa176506b4c1ad7232808f0b65236982766a5c9aa266b9ccc0bb5280d644f5943d8c03648dda40b691adad305d7419e6a5d74982166288cc21763080e6a85394155c4597318e70659d8c8ba3a819684e5a3396a066c859b2373702cdcab3741cdd84354114dd0699a8c89b5344d4dd3577118d335143 ++
      wordBlock 18 5 0x33000d4003dad14c006508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m3060.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3060 : BetaIrreducible3Modes.m3060.Ranked models[3]! BetaPrefixes.p331 89 119 :=
  (((((ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows39
