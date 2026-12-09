module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible3Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible3Rows32

def input0 : Chunk := ⟨98,
      wordBlock 18 55 0x190666b67696eeb044f208dd2dcd9d94676b1c1737264aa4c9a9bc6c11bb1b2b1364c6d732b59cad87415bd1c49986070a21ca2baa182ac35b14431510c587b228866e51aab172221c9aaa7172a460a93c6c470b332b1310c4ca3135cc9d87472a64179a0b56a162905ea43bac12bc82d7412bd05cda860a54434288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible3Modes.m3222.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨99,
      wordBlock 18 59 0x2a1a5a96974b73676b1ada5705cdc270712a1c850736aa96d6b1402c732b344acdaac4d931b5cc8c032b59cad87415bd0a0347126514198a06861690c6aa182ac35b040ec450c5443161ec821728a0d040d9056661a19a5468695c9aaa9162c530c4aa3135cc8297276164179906e66161aaa1a41ba9468a7152c133b11a322a0d05ce9510⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible3Modes.m3222.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨101,
      wordBlock 18 60 0x68635c14b7362b2ab1d054f46ea661019d94682b5a840712a1c8407264aa500a9bc6ada5b0cc2c6cab1ccb20adc9a272749cad8746cad1c4b4b4b6411994506aaa5acb570a2290c6ab0d6c510c54432288d040d9056662a19a5466e51a1a56a1c1c888a435aa4e1a93c6c470c4aa31354c9d87414ba43ba9c54b04cf20b5c8ac326b1d04ce9510 ++
      wordBlock 18 1 0x19c74⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible3Modes.m3222.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨105,
      wordBlock 18 54 0x7052ea1a5c43599c546b695c8507260a96d6a9402a508a9bc72aa1cad674b4b64119a18570a2290c6b040f1510c821728a0d050d9056661a19a54721c1c888a435aa460a9462c470b14c2cd0ac4aa31310c4d732318641b9989868275aa996aa86906ea51a29c54a71b2c133c82774133d1cc9a860a54434288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible3Modes.m3222.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨106,
      wordBlock 18 60 0x7056dc95b73649a18d7052dcd8ab12c19d94682b5ada570ac1c4a87264a90f6a5402a4e9a9bc6a918b1bcac70ac6d732280c8c032b61d056f4508d1bcb4b4b68215acb570a22c308c8c234143662a19b9468695aab172221c8a8722c290d6a9386a4f1a9462c10bb332b12a8c4d53135cc8a632761d052f42a8a43bb20b5c9ac742b0b33cb2699 ++
      wordBlock 18 3 0x1ad8d7054d9da4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible3Modes.m3222.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨108,
      wordBlock 18 54 0x6b675c94bb044ec72a676519dac705cdc992736aa9daca8676a500a9422c02bb1c2b1364c62632b61d2d2d986068215c288728ae965eab0d6c103b0c22c510c5443161ec82172288d050f4b2b72221c9aaa51629c5ca9162a460b11c31310c4d732318c9d85905e686769528c8277417366eb1a860a54434288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible3Modes.m3222.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨112,
      wordBlock 18 56 0x10ca01dac0932446f2136aa403391223105ec64431918c6d732b61d1b2b46f2d1c48151006eb027590a1804cf28587a1bac88a222ae9c5443161ec8a20139404e7013ac093c425610967448ca123a848f28485a121e84bba2ab18abc642a8c4c43135cc8c632761d0ca3472a88ac22c259282e4cea90a224a2bc9d674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible3Modes.m3222.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨113,
      wordBlock 18 60 0x76b02585096b42da510cc04982136aa101e84a82201d8898222808ad664280912a246f29334b105ec5b5b1910c6d732280c8c034300d1bcb4712054401bac09d642860133ca161e869b21bacc5443161ec597b2085d040c12d6093c425590958448f28487a12a88abc712a8c4c43135cc82972761d0aa222a08aa872330c9dc74133d0cc32759 ++
      wordBlock 18 3 0x4510114c01384⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible3Modes.m3222.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨114,
      wordBlock 18 60 0xd252c138404e901dac0961425ad0b69446f212d2c4daa876b226b1900ae403390a024488912a246ca91bcb1344c52a31918c8c032918d00af4033d12234b4b06eb0286010c204cf2869b21bac89a67230804d7013ac0956425a51232848f21252e22988abc64a339332b12a8c8a6326a1d042e22a088ac22aa190ac3209d90a232759d0a234308 ++
      wordBlock 18 6 0xc6403494308c63122ec58bb2741⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible3Modes.m3222.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨115,
      wordBlock 18 60 0xc58bb4702d24cc19100765024c10963426f10ad842da510cc046f212d2c4cea8765220b58aa26402b900ce44a891bca4cd2c64432300c9a27402bd0c034488d12a346f2d1c4b4b4b051401510133ca2288c5443228804bb81394093c448ea123c8494b84aa22ab190aa24ccac4d53276188ac242b09282f2330d04cf4330d1cca2c3590a224a2b ++
      wordBlock 18 2 0x114424d8a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible3Modes.m3222.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨116,
      wordBlock 18 60 0x76b0233010cc04b4b136aa101e86e722280900ae4280912224b4b9334a4daac4d131616c8c0326f1c9d272898d0a034528d1bc81450054401bac09d644308133ca161e86eb2228889a67161ec8a232308d050c25590967448f21252c49aa8485a129884b5a22988abc62c1dc4ca3135cd052f4328d1cab209dc8cc34133d1c2b4732928af4288 ++
      wordBlock 18 2 0x86e524a13⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible3Modes.m3222.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨117,
      wordBlock 18 60 0x4c602518111c21b948aa072571d252c13a405b581b5c07650258d0a4602da5114204b4b84a0212e686d721d5487652203588276227088a022ac9900ce44889334b1300c4dd32300ca4632a99d09c346cad2c2c27590a18043088587b161ec597b2085c8c202559095842571125ce22988b0764a33c9d87410b8aa672771d05cf470a90a234308 ++
      wordBlock 18 4 0x54001da4114002308⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible3Modes.m3222.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨118,
      wordBlock 18 60 0x52a01dac0b69444a8114a04953126484b4b136aa101e84a02161685b5a1b9c875521dac88076228090a0246ca9334b101ec4a031364c5b5b1910c82b72280c9d272918d0a0346cad1c48151006eb028608587a1a6c86eb22aa9c5443161eca280139404e7013ac0967425a51252e122e8b0771310c4c6320a5c9d874328d1caa22a08aa862ae1 ++
      wordBlock 18 4 0x6d50432886d531b54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible3Modes.m3222.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨119,
      wordBlock 18 57 0x21ba4882174702076b02da510cc048d2136aa1280871521dac88276227088a0246f29334a4daac64431918c9bc72749d0c034488d12a346f2d1c4b4b4b05140151006eb0286010c204cf2869b21bac89a672085c8c2328a004b58135c04eb024f10956448f28abc71310c4d732298d042e2aa1c8cc34133d1c2a4288c9d674288⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible3Modes.m3222.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨120,
      wordBlock 18 60 0xc58bb44b0d252c1b5c07650258d0b694450811bc84b4b852a21d94900ae403390a02448891bcb102ec52a31918c6d732300ca4634033d0c034488d2d2c275910c204cf288a23208504bb8135c04e5024f10956448ea123c8498a84aa212d684bba2ab18abc64ccac4aa31354c8a632761d042e22b08aa6642b09282e4ceac9ac64288928af2759 ++
      wordBlock 18 3 0x3190008c63122e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible3Modes.m3222.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨121,
      wordBlock 18 60 0x86e5226e19284f2561d054c1dac0ad84433011bc848c2136aa101e84b1a12f68585a1d54880762ac98b696402b91b2a4b4bc4d9316d6c8c032749ca46346cad1bcb4712054401bac133ca161e86eb31510c587b4103d2cac139404e7013ac093c425610967448f21262849aa8485a121e848ba4ccac4c631328c9d87414bd0ca3472ac8cc24a2b ++
      wordBlock 18 4 0x9004f46d206d502af1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible3Modes.m3222.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨122,
      wordBlock 18 60 0x4d90137406d701d94076b04508114a04b4b136aa128086d721dac88a022b61900ae4033912224b4bc4d931898c8c034712054401bac10c22161e86eb2228889a671510c587b2085c8a234b2b04e50139c095842571096744973126aa22988b0762c9d928cf1310c4c631328c8a632761d0ca3472ac9dc741738b0d64288928af2759d0a234308 ++
      wordBlock 18 2 0x10ca21b94⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible3Modes.m3222.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨123,
      wordBlock 18 60 0x76501dac09614258d096b42da5126484b4b8407a12a0852a21b5c876b2201d880d622808ab26403390a0244a891b2a4cd2c417b106ec4a031364c5b5b2035c8a032749d0a0346cad2d2c1bac09d6428608587a1a6c86eb22aa9c587b165eca280139404eb0494b125cc49aa8487a12a8c4d53135cc9a87414b88a822aa18ab862c25c9dc72759 ++
      wordBlock 18 8 0x76904d92d256c1d5c1362b494bd25cc1384⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible3Modes.m3222.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨124,
      wordBlock 18 60 0x76b02da511b2a2a89900ce448891bcb101ec43bb1616c6443201dca4634033d122346f2d1c48151006eb02860133ca161e86eb222888aba71510c587b2288ca280139404e7013ac093c4259d0969448ca123a848f28485a121e84aa22ab18abc712a8c4c431318c82972318c9a874328d1caa22a08aa864a0b933ab20b5c9ac64288928af4288 ++
      wordBlock 18 4 0xd244c432811eab1928⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible3Modes.m3222.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨125,
      wordBlock 18 58 0x8c00451008cc024c9093a443301122046f2133aa20b58aa26402b900ce4cd2c417b1910c6d732300cad874300d122347120514015100a1804cf28587a2288c5443161ec597b2288d040c12d604d7025611232848ea123ca12a884b5a2ab18abc62c1dc4c43276188ac22c2590ac24a0bc82d72330c9dc74173d0cc24288928af2759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible3Modes.m3222.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨140,
      wordBlock 18 51 0x341132a460ac25304acc6ca489812270509c14daac54a32689cad874488d14a347122b0d51860528ad4cf2c5443165ed2cac9b9429094a43529674c7aa475712870521c31310c4ca32318c9d8496163282d161649dc528584b09720b5d04af417325440961e26eb0ca2b45879165e49d652860⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible3Modes.m3222.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨141,
      wordBlock 18 56 0x2aa04cd8226e10a6a131e089dac2aa84ada5336a91d64489812b594ad854270521014850536ab14a8c64432b59d0c0344a8d1c48ac3531440cd32469b31510c597b2085d040ca41d29094a435314c0ca33459b9186849d871310c8297276146141185849dc528584b0972330d05cf4330d1cc89510258789bac4597b2759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible3Modes.m3222.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨142,
      wordBlock 18 58 0x27691135c45999274151ea94d0a26460a6b12aa84ada531bc8cdaa4610122604ad6546f25250f106ec4d1314a8c80d72300cad674033d12a34508d1bcb4b4b29a64ac35461814a2bc8c20962e290d4a518328cd166e461a11d5c520cd494bc8297410bd052cc50831c28ca0b32c2f209dc82d726b1d1c289bac49d652860c9d674308⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible3Modes.m3222.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨143,
      wordBlock 18 60 0x51e491354d14c09ba427650a6b12b694c02b304ccc792459d91d6449d2528404ad852da5500ad427051e2948405254f14a8c5b5b2035c82b72300c9a272749cad87402bd122344a8d1c48ac3531440cd32533cb1510c8a23410326e50a435314c127615202d482b520cf12a8c4c432761d052cc78a4595918504755320b5d1cc89510328af4288 ++
      wordBlock 18 1 0x12240⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible3Modes.m3222.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨144,
      wordBlock 18 54 0x449589d942aa64c12b304cccdaa461011910489c127494a1012b59509c1494352d2f2300c9d274488d14a346f2d2d2ca699528ad4cf2534cb1510c82172288d040f414326e511d5c4a1c148705252f1310c4ca3414b254a0961626e70c508314a0c70a461432330d04cf470a258789bac328ad2759c9a672759⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible3Modes.m3222.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨145,
      wordBlock 18 54 0xc41db1500c942345002589896d626e909d94280d4aa992ab84ada5314012260489c12b594b695478a5250d4b4bc417b1918ca4632a99cad87450829a64ac35461832085c8c23414326e50a41d290d4ca33471712870521c31354d042cc78a32c2d1d54c82772771d05cf470a25879165e49d652860c9a674308⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible3Modes.m3222.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨146,
      wordBlock 18 60 0x44d5147aac9a04aae12b694c12b336a9184047191226049d2528404ad85478a52101495352d2d4d2a536ab101ec41bb1528c82b72b61d046f44a8d1b2b4712d2d2cc510461831510c821728a0d1c68962e26e50a51829674a5a549d852c1d520af1310c4ca320a5c8c6326a1c9d87472a258589b9c31e291d54d04ac961e26eb0ca2b458792860 ++
      wordBlock 18 1 0x1479a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible3Modes.m3222.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨147,
      wordBlock 18 59 0x9d8429a049da426e10a6a132c0d16664a4c14d0a26e90a5852a460aa992aa84ab592b694cdaa4644119184898127494a1012da5509c14b4b536ab2749d122344a8d1bcb4b4b29a64cd32533cb1510c82172308ca283410329460a530314c1166e461a14870c4aa31310c4d7320a5d042cc50832c2d1656461434133d1c289bac49d672699⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible3Modes.m3222.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨148,
      wordBlock 18 60 0x44d51135c49d0718a8d12c0991826e90a6b12ab84ada5300acc033312a0c6f231e4916d64759126f149d2546f251e2949435254d495b52d2f14a8c80d72918cad874033d12a34508d2d2ca6992b0d54cf2c82172308d040c9518258b89b94290d4a51829694ca3347571482b520cd494bc4aa31354c9d84c78a3282d1d54c82d7470a49d672699 ++
      wordBlock 18 2 0x44d914792⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible3Modes.m3222.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨149,
      wordBlock 18 59 0x1135451eab1056c9463453028674ada5304accdaa459d9184049d2528404ad8542705254d4b4bc54a31656c8c032749ca4632b61d14a346cad1bcb4b4b334c94cf2c54434103d1c689b9429460a5a5314c1162e49d8528704b075482b521c31328c9d87414bd0ca09528258589b9c31e291616461411c54475534133d1cc8961e26eb0ca2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible3Modes.m3222.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span3222 : BetaIrreducible3Modes.m3222.Ranked models[3]! BetaPrefixes.p331 34 64 :=
  (((((ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=56) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=57) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=58) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=59) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=60) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=61) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=62) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=63) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible3Rows32
