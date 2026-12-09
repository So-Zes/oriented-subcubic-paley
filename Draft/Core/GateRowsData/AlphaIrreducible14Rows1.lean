module

public import Draft.Core.GateRowsData.Suffix21121
public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRowsData.Suffix31121
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.AlphaIrreducible14Modes
public import Draft.Core.GateRowsData.AlphaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.AlphaIrreducible14Rows1

def input0 : Chunk := ⟨73,
      wordBlock 15 60 0xce295d31817315d7032e57a80ed1aeab5158c9c413a617740f2b1ed15246a8835406e88dd14c2358a131826362c6cd9a3338b674cd221aa3358ceb59a2b3456a8aed54cae9d75970d763a2603cc0d588f315e7034e469cad3a1976b3407a81ad429a953807b01ab0757519847a8af63a0 ++
      wordBlock 15 2 0x2b183c65⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : AlphaIrreducible14Modes.m1301.check models[1]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨74,
      wordBlock 15 60 0xd744c0b98aeb81e72b0e565eb151aeab5158cb50cb0737104e985dd13da2a0e7510ec885c60c2358a0f142e305c6c7a20f488695ad6b3ad8e8acd15aa2bb55370d763a2cf219e5980f302b623ce069c81b95a7432ed6680f502ba15750a6a42dda2c03d80ad855b8437107745708f6306 ++
      wordBlock 15 1 0x574a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : AlphaIrreducible14Modes.m1301.check models[1]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨75,
      wordBlock 15 60 0xae98e079cacbc2c7ac4c1cd854b88274c2f6b2839d441a887540ee305d14c235856b1426362c6c792a7345668cce99a40f48d6a8cd633ad675b1d360aa99758f0d661aec74d9e5b5d1b01e6056c479c8d395a7432ec65db1d01ea05746aea14d4a9b859807b015e2347087847b388e1ab ++
      wordBlock 15 4 0x7ac0f2a6b38d74a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : AlphaIrreducible14Modes.m1301.check models[1]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨76,
      wordBlock 15 60 0x72b2f0b1eb1501da05946b2a14542cab50c1d1854b26064e8d115c22b88274c0f655ed65074ae237196e8a611ac23b8a17181e305c6c79417346674cd107a56b58cd159a2b54d82aa6554dbac786b33c86795606ae469cad3b19a91170b2ecae035c0eb88d1855b883732141d6a22e3a0 ++
      wordBlock 15 6 0x1e303c65ace9ae818163818⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : AlphaIrreducible14Modes.m1301.check models[1]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21121.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 15 60 0x363a6e9514326334ce69d2d422295c58cd0a06178c505951b2b366174cae99ac50aca1614a92b565a38b6716d12e2a6868d8d1b4c4c6899d1368a819503ca4694af2d155b2b08ca11ac27485eb298e5b1cc29995259cd6574b1d2886a21a182950537469d39421c28699aa698d3474d15 ++
      wordBlock 15 51 0x63451d1454c332a8d8d6d544ce96b93694c2322858a0646acc0d191a42bc88d113a40f5885312a4a43148e299c5538d471ace36bc9bd538aa79551aaa41548aa9955b57090e131c36387450e8e5af4c639ac7368e6d595022b545c4cc219a1d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : AlphaIrreducible14Modes.m1303.check models[1]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 15 60 0x585cb59a08f4a8d99ac50aca16148529105320a8315ac2de45c40bc81795343c6a30d8d1b1e374098d136726f24e98a079422a8465220a4694af29905856b1816d64260850b287a531ca88959d2d8e615cc6299a136b0a21167334cb3458a23167434c069893464d10846932b0d31acac ++
      wordBlock 15 47 0x64791d0442b885912b22671844308c8a15346c11a8605141a5d2cd66223c66410af223444c089d214242f089105230a671ac8359c9b213c8279559a0b642131c36394c52e82631cd632a046e95319a6734e96a071422295c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : AlphaIrreducible14Modes.m1303.check models[1]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 15 60 0x343a8a194ae2c6684630a06178ca1d951b30ba66b148529525418ad6168e2d9c5bc8b881acc369898d5368a6f24f22a06540f28465220b18166aada25b5908d613042f595912b3a5a64c629953358a6d61442595d3458a231a6034c4a2154434b1a9a2050a4ad4a67252b50a193474306 ++
      wordBlock 15 45 0x22708a9888c4c68199146c50999140c5022ce06118d3322854d1aa6522834c66223c6440c8d1ba1448c8981318a74a806b03d6214c4a989913350a66154c2daa5d30d471ace36b49c4148f29915b5309ca1b11502⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : AlphaIrreducible14Modes.m1303.check models[1]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 15 60 0x99ac52a4a6415032a0c5520ad616ce2de45c40bc8179535186c68d8f1b63374099d133aa6ce4e90a119468299058c0b5816b1ad955b590a0e142c2f286c10e825674b5996c732a6655ccd09b2b36b0a211a654d16a212180cd16288c59d4d302688510ab2ae181cb1e9a205c453394a8c ++
      wordBlock 15 45 0x18d047411520c22144429946114c231a6645068a15440a99486050d86281c506223c644103aa26046c0a10a055c48889905b40d6727904f2aa4796c8427596c135826b195022e266e953a5a84458cd047a140ca8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : AlphaIrreducible14Modes.m1303.check models[1]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 15 60 0x9ac736a4ad51713343a8a193a5a95c84632876546cacd985d32ba66b15032c6a5a38b6716d12e206d30dac9b634da29bc93a4274c503ca40d4882cd55ac0b6896d6423586c12a225474b59985332a6655ccd19ac536b1345c3014d10a21544343039a213444d0c9b1952b50a1a17a268e ++
      wordBlock 15 58 0xc6898d533288d848d614cd30326078c8c9a8b46c48d8d489c4ab8a908a04a65154a2e966b35141a2854d1a9c4d4ca45039a265404c81991037428d813a540ab81eb10a624444a9290c5238a5594cc299c5530b7a174835106a38d671b604e20a44548ca9915a20b4456c8cba2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : AlphaIrreducible14Modes.m1303.check models[1]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 15 60 0x5088a5716b342818a0b30b8a15942c29105520ad596352e205c54bca9a1a343c6c68da61b594c6898d5388a7484e98a079423291a52b2b18d68aad958465091a1b04a1a95112d66654ccab9b4459cd345cb1d28865119654acab86072c6a68815052c645c44d8ca6324e9ca10cd31cd15 ++
      wordBlock 15 52 0x8a9c6078d8c2235890712ae6d2a281308c82a5141c11a86c3140e6b3181a32066440c8d215e446889d11b029588157122225494ab4e2a9e5548aa9955a21098e1b1c3a287472d82631cd609ac7368ca8115aa2f26610cd0e9b1d374a98cd339a81c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : AlphaIrreducible14Modes.m1303.check models[1]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 15 60 0x751aee95e6ad74eb8cd735b389e74bd746c079815b0a962bce119c42b8867206e655d0cba8e76c7407a815d035a0e946aea21d446a90b533aa81dc2cb8c7765700f60f5c235891b142e303c60b8d8f31966cece2ae345c6ad54caa9d8e8b1d1b84374c75416e8ae286cd1cc3d68af61ab ++
      wordBlock 15 42 0x1e575673d63af35aba5eba572b8f346ad5574cc5e3ae89a54bda2a4e95b4748d6b4c6032c0b181930346234e065d0d3b1aa03340b281950a9a85970a6e54e019c05380b30196034c0e988cb31a6674⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : AlphaIrreducible14Modes.m1303.check models[1]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 15 60 0x6150c6a1a643884751aee968385118a885532aa815c66b9ad745b054674bd320c079815b0ac623cc579c2338857234e655d303a88a03d40ae83950f2a235510ea235488b859734300f60acc23588d31236285cce59a3336761a861e4eb3aaa6554ec3599e5583aba63a0eb8c19c6863a0 ++
      wordBlock 15 50 0x1eb1ea1ed51ac0cde31bda0ada180bb019eb1ad63dad39e6b574bd74ae071e68574cc1e1ae819d0344578c4f2b1ecabdacace56342c886366c90b922348d6a8cd698c0b181a381e723ce57a8165034a35950aea1655acc05983cb1796675⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : AlphaIrreducible14Modes.m1303.check models[1]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨17,
      wordBlock 15 60 0xa885540acad5c66ba2d84631b0b03560e4c2a588f3846710ae219c8d395a7322e981d313a8e7745407a81ad072a1e5446aa14d446a90b52a6a665506ab537342ed15dacc03d80d7054e0f5c235898317a6362cce59c41878554ac742c3c987a38d5a2b386a70d663a2c50d8c1b34730f5 ++
      wordBlock 15 44 0xae215e475476b1e79acf3468ae574cc1e186ab118eba278c4f689ed65672ada36342c886485ce2dad335acb0196052c565c0cb81ea03346a68d65c29bb5380670796235c4c589cb17ae6356990e6528385118⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : AlphaIrreducible14Modes.m1303.check models[1]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨21,
      wordBlock 15 60 0xa6c1510aa655502b8cd735b0ac6281c6038d87389e99060e8c2a58563846710ae40dd303a627632ed668395074a235511aa54d503aa0d7342e88dd95c0eb82a70566119c23589d3142e688cd18c3c28ac61a861e4eb3a8acdd63cf2ac1d5855b883a0eb447aa22e0abc23d8c19c6863a0 ++
      wordBlock 15 46 0x1eca56cad6c2f19ab89ea8d7952f642b3a56c8d635ad235b03cd6ae97ae95e685748d740d115c213c627958f656a80d672ad9d5bcab88d903b2358a13254e883d519ac675b1b959ab598bc985434c87088e211cca3a8d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : AlphaIrreducible14Modes.m1303.check models[1]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨22,
      wordBlock 15 60 0xc1e588d731ab0a865e8e651d46d118a6c1532acad5cd6c1518463180e5a9ce26c0d5854b1ac710ae219c88395a7323407a81ad0f2a1e950a6a4454a9aa0756a6e88dda2c03d83d708ce15ac5078a1717a6303c6c58d8e8ac554ac742c3c9c68b8d5a2b35532eb1e3a2710782af1433acc ++
      wordBlock 15 44 0x785cf352b89d6f4af23ab31e6b574b62b0d339e68d15caa9756aaba4574cc35588c75d132867b595336b6756d1ade55c474886b4cd6b3ad8d80cb02962b2e065c0f3911743d40668d6548eb85372af00ce029⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : AlphaIrreducible14Modes.m1303.check models[1]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨24,
      wordBlock 15 60 0xb95780b301966746150e112a81574ec1518563140e361cd17ae8d80f302b62bce069c81b9107510ed31dacd01ea05740d683a50aba233446a8d5d446a91152a6e885d95c03d80af01ae0a9c233846b11a6246c5078c0f182e363cd119c4338ae74caa99553b1d163a36156e10e8af61ab ++
      wordBlock 15 46 0x1c0ebd607ac6f19ab39b26372b0f0b1e31bca97956f68eb195674d6355d2f5d2b81c72b956a992332746952f655ed1511dd235ac65816303262b2e079c8cb95972bce869d0f3b1aa05940caa15d42ca90756aee15dca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : AlphaIrreducible14Modes.m1303.check models[1]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨0,
      wordBlock 15 53 0x1b5c4de336a8c8a991a3418898d13a261181eb123a254cc2220e90468b6a9ace36bc6d8d37aa9155234a65566aad955b46b6ae5a64b639747318e6b1cdab28525414b8a9a1e374698d53a7281a508708d21434a8e98573354a231a634d1ca216181cd15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : AlphaIrreducible14Modes.m1309.check models[1]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨1,
      wordBlock 15 56 0x318c5c29652cb0b299a6d711d1c36623565cc8c8d1a0c446a89d11b1a85e543d0ad483a146c34cc8a14ba71a8e359c6d3948d2cd55b2b098e1b1c3a394c72d325af4b639b2a50b0a829632343c6e8d3a7281a508cb0b211a4235850d0bd65474ace34c69a3a181cd15⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : AlphaIrreducible14Modes.m1309.check models[1]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨3,
      wordBlock 15 60 0x2cac5234a6294c6299a6578dae20f55335153a6d515853734984542f40f5891d2a66608cc2299d29a361994505291c52a4a6716ce2e9c6d3136aa7955234b3456d14b4c28525414b8a9a1934346c68dd126344c6a99d13a6274e508ca57a1434c2c99533344a2316744d1ca219654cb1a ++
      wordBlock 15 4 0x98a91236266cc21⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : AlphaIrreducible14Modes.m1309.check models[1]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨7,
      wordBlock 15 60 0x95425959652cb0b299a6344caf1cd545eaa64d4cd2ba386cd15322d5c74e2b0a6468e8aa23544e8a04542f294354c7088a163442b89531a38c2322858a0652a4aa616ce2e9c6d8d36728d15234b3556cac27487452d8e5d1cd952858540cad5a6325086a57a11a428585ea698d3474d15 ++
      wordBlock 15 2 0xb852c54⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : AlphaIrreducible14Modes.m1309.check models[1]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨8,
      wordBlock 15 57 0x448d899b3084b2b452b9616533507aa9938a9c68310af4486899d304661128815133140e28294a9299c5538b7a974e4dea9c553caacd15b45298e5a64b639b4450a4a1595052b565c54bca9a19363498d131aa6744e989d3940ca843585930a6654ccd1288c698d3472ca9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : AlphaIrreducible14Modes.m1309.check models[1]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨10,
      wordBlock 15 60 0x9542b294dae20f54746a64e1a1c3669b544468c8a9995341870ad0af2234448c898d13a2363585503d616344a9984441d0d33228629526a38d671b4e5234a65566aad155b2ab6ae13a4a6396992d3a5d1cd639b5650a4a8195ab5032a10d615c234850d2b3a615ccd52886698e181cd15 ++
      wordBlock 15 1 0x2233⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : AlphaIrreducible14Modes.m1309.check models[1]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨14,
      wordBlock 15 60 0x45090d0e2a74b5c9b4a5614b871716332a6830d0e1b8c42bc88d11b1a60e50b4b08e07942848569121626716554d1b046a58716ce2e9c6a30d6726ce5234a6556cac24384e92d325af4c6298c7358e6ca9506343c6c7933aa74e5086a115615ac628469287a5464c2b288c698d442c306 ++
      wordBlock 15 3 0x6409409ccea⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : AlphaIrreducible14Modes.m1309.check models[1]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨15,
      wordBlock 15 56 0x47411530c88199044689839421285e891932a0c231a66450ab2a218114ac29905a20b68174e35186b3948329105320b3416caada086c70e825a64b639b5850b0ad61710343c6c79339274e503ca1194af2c2c58c108d2142c2f2951930b26564cd034c69a221834d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : AlphaIrreducible14Modes.m1309.check models[1]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨16,
      wordBlock 15 57 0x23a04e1d1538d8c223444c0983932aa850803d13226544ce0450a9a3535aaca88a0d2c2258c14852d9c5d38d441ac836c69b393caa8d05220a6416682d9084eb2d8e5d04c609b2b36b0a15942c2a0c56b0dd0274e508708d2142ca88959130b26561445288c698d6564d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : AlphaIrreducible14Modes.m1309.check models[1]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨17,
      wordBlock 15 60 0x9aa9103a60a450e31a08e8213843668a9c5614c0f191033209dd142142f0890b2b2a5711a5a86045338b4416c82d9c5b40ba726f24e209e55468291a5320b6b2130427287412d326d615062e206c6931a26744e989d3940f284652bcb0b163142f2985932b0a22967434c49a213464306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : AlphaIrreducible14Modes.m1309.check models[1]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨18,
      wordBlock 15 55 0x1152e2844d2a4740ae821b34c559b4a6418c88191a332a983942f44888de52a80c2343022d9c5b40ba71ac836c69bc938828d05234a6416cac24687412d8e6314d639b2a50acb881ba04ce49d3940f284558c50bca5444ac89856510cb391a6034c69a21442c306⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : AlphaIrreducible14Modes.m1309.check models[1]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨19,
      wordBlock 15 60 0x4508a262284278c52310d988d615882b505e50c881b0e42bc8919131c2c6885712222644ce228d69ad0a4414c82d185bc8ba61ac8359c6d8d37928d05321090e131c27486c7298e5af4b63974136b0a159634343c6c68dd026344ce499d16164234943d2a22656144334c49a316564306 ++
      wordBlock 15 3 0xa661119a366⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : AlphaIrreducible14Modes.m1309.check models[1]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨20,
      wordBlock 15 60 0x30ba53a0c811855456b14211d0454c2b1056a0b991794332a6e313ba402b81e50bc224644c895952b8a654184334b45214a4414ac29905bc9379291a532ab4416d0424587412d326b1cd959b4050b0ad61b1a4c6899c933a274c5086b0ad6312d6384690a166164cac34c49a31442cd10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : AlphaIrreducible14Modes.m1309.check models[1]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨21,
      wordBlock 15 53 0x23a086cd1530c831910323c88d1307285e89193381142aca886052c60a5616882da05bc8ba71ac836c69bc948329105320b3416caada096c731826cacda0285650b0ad617104ce49d3940f284358c108d2142ca88985932b0a21944534c69a221834d10⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : AlphaIrreducible14Modes.m1309.check models[1]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix31121.fits)
  all_goals decide +kernel

theorem span1301 : AlphaIrreducible14Modes.m1301.Ranked models[1]! AlphaPrefixes.p32 30 34 :=
  (((ModeRow.Ranked.leaf (j:=30) (ids:=AlphaPrefixes.p32) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=31) (ids:=AlphaPrefixes.p32) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=32) (ids:=AlphaPrefixes.p32) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=33) (ids:=AlphaPrefixes.p32) input3 (by decide +kernel) h3)))

theorem span1303 : AlphaIrreducible14Modes.m1303.Ranked models[1]! AlphaPrefixes.p31 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p31) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p31) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p31) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p31) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p31) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p31) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p31) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p31) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p31) input12 (by decide +kernel) h12))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p31) input13 (by decide +kernel) h13).append ((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p31) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p31) input15 (by decide +kernel) h15)))))

theorem span1309 : AlphaIrreducible14Modes.m1309.Ranked models[1]! AlphaPrefixes.p311 0 14 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=AlphaPrefixes.p311) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=1) (ids:=AlphaPrefixes.p311) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=2) (ids:=AlphaPrefixes.p311) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=3) (ids:=AlphaPrefixes.p311) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=4) (ids:=AlphaPrefixes.p311) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=5) (ids:=AlphaPrefixes.p311) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=6) (ids:=AlphaPrefixes.p311) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=7) (ids:=AlphaPrefixes.p311) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=8) (ids:=AlphaPrefixes.p311) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=9) (ids:=AlphaPrefixes.p311) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=10) (ids:=AlphaPrefixes.p311) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=11) (ids:=AlphaPrefixes.p311) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=12) (ids:=AlphaPrefixes.p311) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=13) (ids:=AlphaPrefixes.p311) input29 (by decide +kernel) h29)))))


end Seven.GateBits.AlphaIrreducible14Rows1
