module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible4Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible4Rows4

def input0 : Chunk := ⟨245,
      wordBlock 18 60 0x1757036f615b585b5c95b5a60adb5b5a50c614d7069aa94b5a66c2ad99ae10b196b46b4c8cbda3ca58f2b652f698276648dac3dab468af44ad11bb640ed913b9402e70aba40ae91abb19034d114d3069a28c31a608598a22b4d1af4cae103153c65ac196b465af19b236bd02bb42832c60d50453841550459431961469828ea86b06e0e68ab0c6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible4Modes.m2574.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨246,
      wordBlock 18 60 0xb646c535c16d105b941751068ea8f21652d6adb9ae10b0ed84595b1765069431ae3232f69921666caac3dab500b446ed6f1b640ee11bb9c2ae902bb3a83ae914e3059631965469a28cb3a608598a22b8e2b840ee71a0d58438ea14e5054f18ea065ad196bc66c859b2366c9d9b32ab0e6af40832e60d3a435411650c5953196363ae1ac3bab4e9 ++
      wordBlock 18 5 0x5d5c95b5a60ad992b6d6d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible4Modes.m2574.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨247,
      wordBlock 18 60 0x9587856c6b5b1856d6b84ae50c619b0869aa9404e66c2adb983b6114b1865ad1ae3232f68f0b652c69686e66ca9b0b6b0f6b640ed913b9402e6caba40aec54bb4a835511965469a2ad346b8e2b840ee71a18e72322e8eb065a1396b465af19b0766cc29b32ab0e6b444ed4f1bb46832c60cb9834c11654c658d8cb1a32e68eb86d133b715039a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible4Modes.m2574.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨248,
      wordBlock 18 60 0x1a6aa36268f21650139485ab666b7172e10b0d6b439920ed84595b166486549196b469431a6486b4c8c8da32808ea263c2d9686e5a8999216648d9b0b6b076ad402d11bb640ed913b744ae70aba40aed2a14d30679a982166288b5442e71a0d58439aa155c4597318e70659d8c8ba3a8196a066c85ac198354114d105943af4a8634cb440edc74 ++
      wordBlock 18 5 0x2501bb84ac376116e505d44⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible4Modes.m2574.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨249,
      wordBlock 18 60 0x982b4535c16e1067821a6aa3c8594b5ab646adb9ad0d6b7172e8ca0d6143b611656c65ad8c8da3ca58f2b652369686e601d99b2a6cadac1dab246ad102d440b5b46e6cabb1b2ecd20d54469a298216b8e2b411839aa14e505571165cc635c1a62a3a81968ce5a8196b466c859b32ab0e6ad386dc44bb172ecca0cb98398214dd05953196145551 ++
      wordBlock 18 4 0x19eaad6469406e56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible4Modes.m2574.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨250,
      wordBlock 18 60 0x9406ee12b9a8ac539c16e105b948f21650139485ab6660cbd835851532465ad8cbda503394bda648d99b2ab0f6ac91ab440ad326bd12b43dad11bb5102d6f1b644edc64b744ae11bb9b2aec640eba469a298216d046b9c68539418e7068ca9684e5a8196bc66c859b2366ccaac19adc44bb32834e90e6086384196163aa1ac3bab4e9af4a839a2 ++
      wordBlock 18 3 0x5d9c9487836f6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible4Modes.m2574.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨251,
      wordBlock 18 58 0x15b1866ea982b664adb5b5a50c614d7066c21a3aa52d6ad99adc5c0cbd83b6114b18595b1a56e3c259686e66ca9a82e6a1bb640ed913b9402e6caba40a30c698a22b4d1b840c38ea165cc68ca8cbba3ac1968ce5ac196bc66c8d9b30ab066af40aec44bb172ecca0d30434e90e30853748c89a32c6ac3badc5415346b0c6b440ed4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible4Modes.m2574.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨294,
      wordBlock 18 60 0xb9462e8cacd5875310d4d735b13d9ca9b0766c999b4a976991da8977651e1ad79235e9927a992b0f6ac99ab4c9ad4a2bd12b43dad11bb49d2d4c9b644edc64b9b2b30adcdc4b3b61d456f52b0d4d935689d5c4b5913d82b7615bd8d93648dd9c49b860af3cad510d5d6762886e6a9db9478236b066bb172eccabb46b36a9cdd8751137a669baa9 ++
      wordBlock 18 21 0x1bcb5b597b6b2b6d2c5e8a8ad1c2d25cd4c63692a79226b264b646f59126eac5d3947a221e9aa7b236b460ad3c6dc5c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible4Modes.m2574.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨295,
      wordBlock 18 60 0xd6c4db2666d205d384786b5e585ac3dab266b49d2d903b644ee244bb1b2ed12ccc033712d456f5300d640f5913d856f6364d92176712da409e9a27aeb2b4d1af4cb57596c199ba8176951db84ac19ad113b53c6dc44bb172ed02cda0736a9cdd875113d8d71baa17a609ea5cad306dc54d45cf5374d5dc5b0466e689e185b440ed4d1b71d36085 ++
      wordBlock 18 10 0xdac0dbda5796b5edadacbdad6d6d92b6dc5cb9163535c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible4Modes.m2574.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨297,
      wordBlock 18 60 0xb5b5b6b4b6eac5ed8dad3c75b536c1d9e24479635e9927ae92b2c6acb9ad244b644ee6cabb152ed12cc2b736b1cdccb5300d4cc35903d654f60add8c036364d923769027a68ab4d1b840f534cd840dda4476ac5db9478635e98aac39ab4e1b444eeccabb40b36a9cdc0b5153d4d53608dd9c0ab0eeb7151b0466e689baa9ac31ad103b53475103 ++
      wordBlock 18 5 0x1bcb56d695b2766f695e4ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible4Modes.m2574.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨301,
      wordBlock 18 60 0x6f695e5adacbdad6d6d656f6b4bad3c5b2666d205e48d79616b266acb1ad903b644ee508ba46aec64d456f5330d644f60add9217648dda409e9a2ad347534cd5d65b06676951da8176e11e08dac19ad113b7112ed02bb42b36a1cdaa73702cdd075113d8d71b06e6ea85e982ad306d133b71535344d8277670a6c119b9a278616b0c6b440ed4d1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible4Modes.m2574.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨302,
      wordBlock 18 60 0x792b6d6d6b646f595bdad2dbab17b636b4f1d4d71b48176a65dd9479215e58d7a201e898ac3dab2e6b532736b1cdc2b3b61d456f52b0d4c035364d650f5953d82b76485d92376902dad71b0857a68abcf2cc217534c6ea05da8176e51e18d7a62ab0e6ad386ed02bb42b3741d454f53547ae32b0eead3a7609dd8d13670a6e689e085b440ed4d1 ++
      wordBlock 18 3 0x1b4b1b4b59bda5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible4Modes.m2574.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨304,
      wordBlock 18 60 0x6c999b4816e649d99276a65dd94786b5e48579235e880ac1dab266ad4a2b902b49d2d903b7192e508ba40b3300cd5073b61d4c035712d644f5943d9217648dda409b0856e181ebacb54433085d4d3357596c199ba81769d1da8176e52b066b444eec5cbb40aed0acdc0b3741cdd875113d8235e19d7a66b5173d4d13609dd9c29e085d450f634c ++
      wordBlock 18 9 0x2d65eb4972b264ac9db6b4b7a6a9ec8db7173672a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible4Modes.m2574.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨308,
      wordBlock 18 60 0xcbd8399215324595b166485d941932465ad19b2a32f68f0965a0b9686e5ac99923666ca9a82e6ac99b2b73712cddc7515bd4d935689d5c4b5913d82b7615bd8d93648dd9a276b5c0cb385963175d065958cb3a3cf298a2357590cbb835610e6a85394155c4597318e70659d1a32a5af19b07736a9cdd875113d823434e98c89a3cea8eba7671a ++
      wordBlock 18 20 0x958785b9c9585b30b50d65452ce1a58e3cb594b3a6a2b0d5c4539c1a6a86d9c8ebc65216cd5875310d4d73672a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible4Modes.m2574.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨309,
      wordBlock 18 60 0xd92b4535c1761069aa8db1a52d69907666c20cbd8595b196b46b5c8cbda34a98f29652c69686e6a1b9b2966cadcdc4b515bd4c035330d5c4b5903d644f615bd8d936712dad7034d11658c5d741a68b3085d9d6435610e6a85571968ce5ad19b2173681cdaa73761d444f67020cb18398214e1065851a60a32268ea875374d5dc454d18eaa76085 ++
      wordBlock 18 5 0x5d5c19eaa56c616d7256d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible4Modes.m2574.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨310,
      wordBlock 18 60 0xed04535c176123c859927432f614bd8595b196b46b5c8ca8232f68f2965a0b96a6666ca9a82e6ca5cc2b7515bd4ac35300d5d2760add9217648ddad336b5c14d3069a28cb3a3cf2cc217534cd5d6432ee153c468ca8ea065a339b2166c8dcda8736a9cdc0b3741d9c0834e90d50453841550459431961469828ea875344d827439a218d335143 ++
      wordBlock 18 9 0x5d5c1ad0c5b5c1ad2e56f6cd4035b5c0d69437a2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible4Modes.m2574.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨311,
      wordBlock 18 60 0x9a8ac34f11a3aa36c68ebc75b540cbd852c61765063a41a6486b8c8cbda52c69682e66ca9a82e6cad9b38b3751d4c035330d640f60add8c036364d92376712dad3035511965469a28c31b534cd840c32ee0d58438ea14e50698a8eb065ac196b466c8d9b30a6ccacdc0b3761d454f608dd9c0832c60cb9838c21654c658d8f38855518eba75103 ++
      wordBlock 18 4 0x95b1856d61ad2e56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible4Modes.m2574.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨312,
      wordBlock 18 60 0x16e505d448ebc63c8599b0b5b33da42832f614bd8595b1765065ad8cbda3a898f0b63cd294bda5a1b992373712cdccb3749d456f5330d5d275913d9217648ddad3034d1196573085d4d3357590e6a8639c8c8ba3ac18f30a5ac196bc66c859b2373702cdd075113d9c0832c60d50438c21650c68c21a66b5133d4d13609d153476085d8d33671a ++
      wordBlock 18 9 0x3af11ad0e56c61ad2e56d6da4026a2b0d3c4539c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible4Modes.m2574.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨313,
      wordBlock 18 60 0x1ad2e56d60d5c43b4114d705b94175123c850e648595b176506b5c8c8da3c259686e648599b2b370ad456f6485d92376902dad70355114e305d741965632cecc217534c0d584635c1a62a5a3396a065ad19b2166c8dcdc0b3741cdd875153d4d535741d823767020cb9859431654c658d8cb9a3ae1d4d135751d8277670a0e6885551d8217634c ++
      wordBlock 18 3 0x2561e0edc46b43⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible4Modes.m2574.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨314,
      wordBlock 18 60 0xd646f6b4bdad926a2b16e105b941761069aa8f21730a5d452f672a0d6145d948f29654819686e601d99b2a6cadcca03511bd4d9360add92176b4c0d544538c1658e32cecc217534cd554435610e6a8639c19674698a8c8ba5ad19b0766c859b32b3681cdaa73761d454f5354d5a0432e60e608595319614658d1a66a32e68eb863ce2d5d47634c ++
      wordBlock 18 4 0x9587a521e8d20256d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible4Modes.m2574.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨315,
      wordBlock 18 60 0x8db1a3c8594b5a649d99b0b5b13d6d13690a0cbd8595b196b632a08cbda3ca58f2b652f6992366ca5cca8334a9cdc2b3712cdccb5300d4cc35732d644f60add9217648dda46b6b4cdad7034d114d3069a28f3cb3085d4d3357590e6aa3cc296b466c859b23736a1cdaa73741d444f608dd9c0832c60e60853841550459431a60a3aa1d82775143 ++
      wordBlock 18 12 0x1757067aa1ad0e56c616d706b4b95b5b6b4b0d694535c1761069aa⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible4Modes.m2574.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨316,
      wordBlock 18 60 0x992b434f10ed04535c16e505d448ebc63c85d6d5032f61656c5d941a50c6b8c8cbda52f69921666ca9a82f370ad456f60add9217648ddad30538c1965469a2cc21432ee0d58438ea14e50635c8cbba5a3396a065ad19b2166c9d9b32b36a9cdd073761d8d7367020cb9834e90d50459431654c658d8cb9a3ae1d4d135751d82776344d9c2b5143 ++
      wordBlock 18 4 0x175706b431ad2e56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible4Modes.m2574.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨317,
      wordBlock 18 60 0x95b5b591bdad2e6a2b0d3c4539c16e5069aa8db1a3af199b0b672a0cbd85d94196b632f694b1a5a1bcdd27511bd4d935903d846f6b4c0d544538c8c31b534cd554761030d58439aa18e70659d1a62a322e8eb063cc296b065ad196bc66c1d9b30a6ccacdcab3761d454f5354d9c0832c60cb9854c11654c658d1a66a32c68eb84638cd440f671a ++
      wordBlock 18 1 0x2561e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible4Modes.m2574.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨318,
      wordBlock 18 60 0xd5c43b4114e705b94175123c85da4283daa1656c5d94196b469438c8da3c258f0b66485992366a899aa666c2dccc03515bd4c035913d9217648dda408534c175d33085d4d3035610e6a85571165cc659d8c8ba3a819684e5a339b2366c9dcdc0b372acdd073761d444f67020d50459431a66a3226d45cf5344d4dd3609d18d336085d8d33671a ++
      wordBlock 18 6 0x958783b711ad0c6b4b9585a6a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible4Modes.m2574.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨319,
      wordBlock 18 60 0x14d705b8416e505d8419e0869aa8f217514bd4d70595b1765065ad19e286b5c8c8da3ca59686e66ca9b2b7515bd4d935749d856f6b4c0d544538c1965469a28cb3b3085d554435610e6a8557118d70698a968ce5a8196b466c1d9b2166ccacda0736a9cdd875153d4d535681d8d7032e60e608595319614658d8cb9a3ae18f38b5173d5d476085 ++
      wordBlock 18 7 0x2561e0edc467aa95b5b64addad2c3571⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible4Modes.m2574.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨320,
      wordBlock 18 60 0x16e505d8419e086d9c8f2165216d9ca832f614bd854c91765064c9196b466ca1ae7232a08cbda34818f296528094ac25a1b99b2a6a0b9ab273280cca833712d446f5689d5c4b5913d82b7611bd9217648d0cb3865951a68a3cf298a23308514e5068ca8cbba5a3396a065af19b0766c859b2373681cda8751130d3a465851a60a3aa10e68b671a ++
      wordBlock 18 6 0x9587a521e9585b591b0d6945b84⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible4Modes.m2574.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨321,
      wordBlock 18 60 0x9a8ac535c1a3aa36c694b5832f614b18595b19b286b5c8cbda3c258f34a52c69686e5a239923666ca9a86e6c25cdc4b3732cddc73b61d456f5300d5c4b5903d644f60add856f6300d8d93648d0d34630c6d840f62880d58438ea165cc635c1a32a3ac196b465af19b2366cc2cdaa73702cdd875113d9c0832c614dd054c18c89b5374153463ae9 ++
      wordBlock 18 6 0x1757066ea95b185b5c95b5a64ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible4Modes.m2574.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨336,
      wordBlock 18 60 0x4c199600d5a02f3561d458f672a2d4a0b5ad35858da2336e70dd94396b4e7923a668ea0b3ac6d32664d85937714ed853c254f59156765656d68585b0556c255b0b56d64cc2b73364cd2a73689cdc4b3771ced87515bd4ac35689d5c4b60add8d90d5103aeb15759d5d6762882dea8da3336c4cdb944dd855973d444f608d39034eb9c55dc55d74 ++
      wordBlock 18 21 0xe80b5485b3571d9567692a2e648e9924c9d93c15cc2d73912d6a276489daa276b6435878eb2b4f0d5565e2c098b425⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible4Modes.m2574.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨337,
      wordBlock 18 60 0x3b61730a5396b4e9823ae91306e4c91932664ed853d6454911565656141595b58075695b5b0956d64cd2a73771ced87515bd4c035330d52075712d640f60add856f6300da40b6b5c2e688bbac4c119386055d673085ceaa7675936c4cdb3336e10e41d39e08eb844d9193666565cd5c445b1133681cdaa75113396155771571535374d440f6085 ++
      wordBlock 18 8 0x3b6b530764c9d8e9a24f0d4b5a539ea8eb03⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible4Modes.m2574.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨338,
      wordBlock 18 60 0x55919594b5757330a5d9274d0333640cdb1b3a468eb0b3ae91306e4c91932664d8d938404f191595b5a50d695b5ad316b5ccd2a73541cdd273aa1d456f52b0d5d2760addad70b9a22eeb13046cc217534cd5d64b7a22dea8da3336c0cdb8439e09366e4dd055833575116c0d5b51336a1d8234e40d39614e70ad4d1356b1d8277670ad450f634c ++
      wordBlock 18 8 0x5a0ad3236cc2d75b5c4f0d4b5a53b6153b41⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible4Modes.m2574.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span2574 : BetaIrreducible4Modes.m2574.Ranked models[3]! BetaPrefixes.p331 95 125 :=
  (((((ModeRow.Ranked.leaf (j:=95) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=96) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=97) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=98) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=99) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=100) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=101) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=102) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=103) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=104) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=105) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=106) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=107) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=108) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=109) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=110) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=111) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=112) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=113) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=114) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=115) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=116) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=117) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=118) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=119) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=120) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=121) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=122) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=123) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=124) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible4Rows4
