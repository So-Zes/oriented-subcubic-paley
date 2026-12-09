module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible2Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible2Rows11

def input0 : Chunk := ⟨239,
      wordBlock 18 60 0x16440690398a826b5bae102d05eb614038d21656c63a41ad72537495b465a1b98e126b5c9b296b8c2af6aad033ba30aec64bb1b039030ed8e3b63940d6b903b40d6e06e0ce9035850d6b452c61634859828ca823c258f2b6528094b1a6280ad102b468b5102dcd2b9100398214dd0538418e1065851a30a32c68ea86d4c1156163a2398b1ae05e ++
      wordBlock 18 1 0x3913⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible2Modes.m3330.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨240,
      wordBlock 18 60 0xb42743ba41491869039491a6b4bae102d840ba10054c91640c691a1ad7230ee96a66609d9b296d4c9b7192ec64bb1b0390319b3a5035942d654859891ab02bae40ed035b42d433a40d61435ad14bd864c98ca823ca5948da528094ac252f698a026a0bad102b468b5102e11bb910035410e608538415504594318e1065851a60a3aa1ac1b85585 ++
      wordBlock 18 2 0x8c2d6b033⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible2Modes.m3330.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨241,
      wordBlock 18 60 0xb6142e840ba40039921491057511ae323ac98f68a56d1975526b4c9ae326cadae40abd12b40ced913bb152ece20e40c3b63156345d951891866ce8ed8e50b597656660eac0aeb133b40d6d0b5b7656e0eeb891852c619304654994ac252c69a82e6a89ad402d440b734ae440b9306e4c90d30438c21530468c28cb1a3ae18f38ab4c1af38a62c6 ++
      wordBlock 18 6 0xac0cc5850164426b4bae102d656⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible2Modes.m3330.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨242,
      wordBlock 18 60 0x8d21664899ad2eb485ae102d850b630ae12bba1003992149d056f1196b46b9c8ea263cd295bc65a8996a66609d992366b4c9b0b6b8c2af34ad9130e40c54851765462468c0aed485b7056dd95b807852f61634869438ca02528094b1a6280ad102b528b41dadcd2b846ee4400e30853441530455411650c68c28cb18394318b1a5c1598b1ab12b ++
      wordBlock 18 8 0x8dbca5b4b96d32b6f2b80b859101a2606903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible2Modes.m3330.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨243,
      wordBlock 18 60 0xaf096e900ba40c39020e6483ae115324678a1a408691a1ae32537496a665ac9982766b4c9ae32b4c9ae40ad033b5b46e01dbb192ecd2bb388390315214558d18b9866ce8ed8e5035970965d9599b3ad035b5216dd95b9b38599219526328094a0262809aa26b500af192d500b734ae4c9b940032e614d10554118d1232268f38abce20e50e3a23 ++
      wordBlock 18 5 0x2d01b94076b033b40745900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible2Modes.m3330.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨244,
      wordBlock 18 59 0x230ad9ad2eb840af296d8400eb8457511644c6b8c95b465a1b96b265d54976526b4c9ae32d6d1b644edc64b8076e58dbb192ec6cbb3883b6315214558d19b3a3b639729662e699b3ab02bb5216dc15b7656e06eb891859828ca023ca594a0262809ab26b440ad1a2d440b744832e60e608538418e1065851a60a32e68ea86bce215616b12b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible2Modes.m3330.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨245,
      wordBlock 18 60 0x98a826b4bae102d850b630838d21644c63a41a46a3daa95b465a8996a665c54982766384ae30abcd2b5bc6dc64ba30ae91abb152ec64bb1b25ca5ae40ed485b81b833a40d61452c614bd865491a50e32a08f296528094b1a5cd298a026a89ad102b468b41dadcd2b9102e5080d30438c20e608534415304594318e1065851a60a32c68ea845585 ++
      wordBlock 18 7 0x2b6f21644068981a40c69188c2b63260⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible2Modes.m3330.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨246,
      wordBlock 18 60 0xe40839920eb8459031a408691a1a6486b8c8f68a56d196a66609d9ad326c2dae40ad033b5206d6d1b640ee09dba46aecd2bb3a8390315214558d18b9866ce8ed8e50359765662e699b3ab02bb40d6dd95b83b833a41932465418ca02528094ac252f698a026a0b9aa26b500b734ae5000cb9853441550463448cb9a3ae18f38ab0eeaf3883943 ++
      wordBlock 18 6 0x16d72ec2dac0cc5900b6402e900⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible2Modes.m3330.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨247,
      wordBlock 18 60 0x1614059101a1026b4bae102d656b6142dce2ba10039921491053a415d4459131ad306b8c1ae72302e8eb263da29686e5ac9975526b4c9ae32b902b644eece20ed8c62468c0ae3b6398b9a66ceac4cedc15b7656e01eb9b3a52c6ad402d076b5102dcd2b910034c10e30854c11963468c21a66a32c68eb863ce2ad306bce218b1a5c1598b1ab12b ++
      wordBlock 18 4 0x96d92b6f294076e02e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible2Modes.m3330.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨248,
      wordBlock 18 60 0x1a40e3485ac982b485af6b6d05eba40032660e40839921640c65ad1a4086b9c94dd25a1b9688e5a8996a66609d9ad32b02eac1dab902b49d2d913b8676e485b9c2aec64bb4483903152145d958c0ae3b639889ab02bb7056dd951664865498ca023c2594a0262809aa26b500af192d500b7448534414dd0554118d10699a8c898394397056e05e ++
      wordBlock 18 11 0x6daa9b6b2d813bb0b6edac980bab033b80b83880164406880⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible2Modes.m3330.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨249,
      wordBlock 18 51 0x25b590ee9230ad9ad6eb840b417ad8400eb8456d11ae325a1b96b265ae1975526b4c9ae32d6d1bb192ec6cbb3883b6315214558d8ed8e50359765662e6b40d6d585b81bae2460ce9035ad1664a32808f296528098a026ac9ad102bc64af1b2d440b9324398218e106982af38855858e88ee05e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible2Modes.m3330.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨250,
      wordBlock 18 60 0x983bab0331491858808c2b632609491a56f6ae102bca5b610039921520459131ae7230ee9686e5ac9976526ca5ac3dad11bb7192ec64bb1b2ed1219b3a50b599b3ab02bb42d6d485b5616dc15b7656e01eb81b835851660a32808f296528094ac252f698a026a0b9aa26b440af1b2d440b910034e90e60863841961469821a66a3aa1156165c15 ++
      wordBlock 18 2 0x8c2d436f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible2Modes.m3330.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨251,
      wordBlock 18 60 0xb6142d910ba102e9000e34852441532459131656c6244192363ac995b465a8997152601d989126c25ae30ab902b40ceec64bb34839030ed8c624619b3a3b63942d65c259889a660e99b3ae0eeb8918336414b1858c2193263c258f2b652c69734a6a0b9aa26b440af192d076b5102dcd2b910034c10e30854c18c89a32c6af3aad1338e88e62c6 ++
      wordBlock 18 13 0x25b5b96d7260ad9407458501640059101a40069039ad6eb840b417ad246⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible2Modes.m3330.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨294,
      wordBlock 18 60 0xd585b5910d84af6488da56f6a896c1d9ba896f6a9d1737604dda5c76991e0ad786b6b076ac3dad11bb5326dc64b8676e40db9236eceabb44b30eecc89b3689cdac73712d446f515bd82b763646c0adba2377655e01eac0aed035b7056e6ceced8f5035d807b660e6e991d0767a162b528b41db52b0d846de19d7a66ab0eead3a6bd2ad45cf5374 ++
      wordBlock 18 34 0x76d65e5ad7b6a9edacacbdab6f1adbcaedaccdbcb595bd6d675b5c6c0cdb173b4076d19dd80bb60ee6c2d5bc6474179d85879221ea0bac982bc25b417ad2f6b5c4ad910b84aee528cc2d732b0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible2Modes.m3330.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨295,
      wordBlock 18 60 0xd595b690378e12bda2b5bc6ec64ced8756d1d8d9369026e88dbb63740d5d48575615e01e781bab133ae40ed485b5616e06eb8b1b3133cc5cf3903d8b19b1ad6e101b880741d9d85076201d9827a101e880ad1a2b500af192d440b5402dcd2b9102e4c1b940330adcca033300d4a035330d5ccb615bd8a01b06e6e609baa17a9735173d4dd1e05e ++
      wordBlock 18 7 0x2b6d1adb59d01d7417ab5adb5b5b52c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible2Modes.m3330.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨297,
      wordBlock 18 60 0xd595b6b4b77651e0ad79235e992ad2a6bd12b9236e6caccb1b36b1d49d36244d92376b4c6ed8ddd957891ab02bac4cedd95b83bae6cecc0af3133ce40f3b63d891b62c6d9839b8406ee91d07676101d9927a102b440ad402d440b5402dcd2b744ae4c1b940330adccc033364d4ac35300d8c01eb8cac3bab4e9af38ad133b53075751742d750b5 ++
      wordBlock 18 11 0x1eda56e141bda46f695d246b491ad850ba402e903cc2d752c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible2Modes.m3330.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨301,
      wordBlock 18 60 0x77151eb4caf68ae70acea8756d174275d585781b9e246ac4ceb903b5216e06eb8b1b3133ce50f509d6c6b5b8406e201bba4741d9d84076141d88076609e8407a201e8987aa26b468ad402bc64b43dad440b5402dcd2b846ee440b9306e500b942330adcca0332a0ccc033344d4a035330d5c4b615bd8a0367496c1b9b982b44ced4c1d82776344 ++
      wordBlock 18 6 0x6e141e95bad6b6d508d4bdb62a0⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible2Modes.m3330.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨302,
      wordBlock 18 60 0xcd2173500d54036903dac2dbda27650dda8977651e992ac3dab4a9b446ed481b5b46dd94b9036e70abb38b3b61d640f648d6e40db9436ed8dd09d77656dd95b83bb3943ced8f5035d427766ce6e201d8807a201e8987aa25ea99ad402d500b846ee500cca033300d4ac35300d846f6280d8c01eb8cac3bab4e9af38b5751d82776344742d750b5 ++
      wordBlock 18 8 0x7b696b6f2d6d65b95377695bda57a50ee903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible2Modes.m3330.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨304,
      wordBlock 18 60 0xda40db0766f6a9d94376e71e1ad7ad32b076ac99ae19db9236e70acdd273b616e40db9436ed8dd03574275d19d75215dd95ac0aeb903b76573173ce40f3b63d40d7509d6e201ba6476201d9927a201ea89ad402b528af192d500b744ae11bb94033280ccd135280d4c036280d8c01e19dd45cf5374d5dc7609dd8d13670a7817ab12bb817b312b ++
      wordBlock 18 11 0x1edaab4676e02e7a50eb5adaf096d712b84af3500d585b612b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible2Modes.m3330.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨308,
      wordBlock 18 60 0xd80b834a81644064888cac35616d64436488da463695b0cbd83daa1656c5d94196b46b5c8cbda34e98ea263ac99686e5a8996b265d949ad726b9c9b0b66cadcc89b3689cdac73712cddc7511bd456f5913d8d903b631765466ce8ed8e5c259807a660e99b3b3173d807b660e0d6b452f6193263c2594ac366890d3a75374d5ac63a239705750b5 ++
      wordBlock 18 21 0x36f216d645b5c1b6486d941b6a86dac8d8da5b5996d6e5b5c982b66daccd9db36f6d9036501d980ba60eece44f501d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible2Modes.m3330.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨309,
      wordBlock 18 60 0x18e906b5c95b465a1b9715263849b2966cadcc89b34a9cdc4b3732d456f5481d89136364d9c483b638ed8e50359889b3173ce40f5035d521762460d61435ad14b1852f61634859828ca02528094b1a52f698a033300ccd935280d4c035330d5c4b5732d8a0363000cb1834c10e30853841530463841a30a32268ea8751731561462c68e88e62c6 ++
      wordBlock 18 10 0x9b1b2501dd81b85330173486903cd4035656d94036903⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible2Modes.m3330.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨310,
      wordBlock 18 60 0x8c9833485cd4035246d54003da21532463a41ad723da28f6aa5a99990366cadd40cf5541d5d275943da46839038c0ae50b59521662469983a66cecc0af3943d5217660ed9b3833a40d6b464c98ca823ca5948da528098a026a0b9aa266ac9cca833300d4a0352b0d846f62800e608534415504594318e1065858ea863cead4d1356b1d8d105585 ++
      wordBlock 18 6 0x8c0cf30330d4005246154006508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible2Modes.m3330.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨311,
      wordBlock 18 60 0x1644232b08ee935246d540356560f68857511ad32302e8ea263da29491254c196a265d549ae326cadcda273712cdccb648dd9c4b6b4c0e40c3b63156345d951891862e68c0ae660ecc0af3133ce40f3b63d983a523694ac252c69734a6a0b9aa273300ccd9352b0d4c036300d9a2432c60d30454c11963468c28cb1a3ae18f38b575118b1a62c6 ++
      wordBlock 18 3 0x23033980b85440⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible2Modes.m3330.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨312,
      wordBlock 18 60 0x194223485992233485d585b612bd922368980e3483daa149d05d94196b63cd295bc65a8996a66648d9b0b73712cdccb3749d5a27591317656302b9807b3133d5217601e1664864c11952469438ca02528094bda62809a86e6a89ccc035280d4c035732d9d2432c60d30435410e30854c115504594318d13609dd8d13670a0e50c62c69705662c6 ++
      wordBlock 18 5 0x236f2980bb548d0d4a05500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible2Modes.m3330.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨313,
      wordBlock 18 60 0x1b650350014b985500194035500dac2c34c90e40839920f68856d11765069021ae323da295b465a1b96a265a999ae333481cdd47648d156345d9519b3a50359765662e699b3b3173ce40f3943d40d7509d0ce9064c91952469438ca0252809734a62809aa273300ccd935300d8c0367490cb9853441550463448f38b5751d5dc76344d9c2a3a23⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible2Modes.m3330.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨314,
      wordBlock 18 60 0xd64436480da463691b0d3243ae11644c6b8c8c0ba52449686e5aa196b865d94980766b8c9b2973481cdc4b3749d446f5364d644f6b4c0ed8c54851765462e68c0ae601e9891a62e699b3b3b63d5217601ed9b3833840d61464c98ca023cad94a026280cca033364d8a0367490cb98398214e1063841a60a3aa18eb863ce2d5d44558597057312b ++
      wordBlock 18 5 0x6daa9407632608ee933485⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible2Modes.m3330.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨315,
      wordBlock 18 60 0xe348554918e90691a949d2538495b465a8996a665aa197152609d98e13370acdc4b3732d49d35541d5d275913d9c4b3133d521762460ce9035850d6b452c61952469431a56e32808ca823ca594b1a5cd298a026a89ccc035300d5ccb67490cb1834c10d50438c214d1054c115504594318e1065851a30a32c68ea875133d8d13670a1561662c6 ++
      wordBlock 18 10 0x9b6b053301942069038c2b63ba498a833485d92236898⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible2Modes.m3330.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨316,
      wordBlock 18 60 0x1540065001942355000e6483da215b445d941ae323da295b465a8996a666cadd40cf648dda46839031765466ce8c0ae3a0b9765662e69983b302bce40f3943ced8f5035d4277660e0ce9052f6193263280948da52809734a62809a82e6a899aa673300ccd9352b0d4c0363000cb9834e90d504534415504594318d123ae18f38b5751d8d13670a ++
      wordBlock 18 2 0x8c0cc3500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible2Modes.m3330.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨317,
      wordBlock 18 60 0x164423ba4d595b6500da40c3da214e9057511ad306b8c8c0ba3da29686e5d54976526b4c9ae326b9c9b0b73246cdc4b3732cdd275364d89136364d9b2839030e54c558d17654624618b9a302b8ed8e601e99b3b3133ce40f601e16308654994b1a5cd29a86f5300d4cc35712d5ccb63000d30438c215304658d1a30a32c68eb87575118b1a62c6 ++
      wordBlock 18 5 0x25ba494076602e0d1005440⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible2Modes.m3330.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨318,
      wordBlock 18 60 0xf6b05500194233480cd4035616d84af6488da40c39020f6a85d94196b46902949d25a1b9688e5a8996a666b5ccdc4b5689d640f59130ed8c5d958c0ae3b63952166226cc5cf3903d40d7509d0cd1059921952469431a56e32808f096528098a026a89cca033300ccd135280d4c03611bd8a03674914d10554118d123226d8d13670a8e88e5c15 ++
      wordBlock 18 7 0x6d941b6a86dac9b6b2602e0d4003528⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible2Modes.m3330.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3330 : BetaIrreducible2Modes.m3330.Ranked models[3]! BetaPrefixes.p331 89 119 :=
  (((((ModeRow.Ranked.leaf (j:=89) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=90) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=91) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=92) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=93) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=94) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible2Rows11
