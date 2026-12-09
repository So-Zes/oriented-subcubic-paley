module

public import Draft.Core.GateRowsData.AlphaIrreducible18Book
public import Draft.Core.GateRowsData.AlphaIrreducible18Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts35

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1827_addresses : Array Nat := (wordBlock 11 60 0x961282484808e118228440861082084007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e0980a8140260480881001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x1da3b0758ea1d23a0738e61ca390718e21c23806f8de1ba3706d8da1b23606b8d61aa350698d21a2340678ce19a330658ca192320638c618a310618c21823005f8be17a2f05d8ba1722e05b85009e1382684c ++
      wordBlock 11 60 0x2fe5f8be97c2f65e8bc9782ee5d8ba9742e65c8b89702de5b8b696c2d65a8b49682ce598b29642c64308590a2124208390620a410819022024007f8fe1fa3f07d8fa1f23e07b8f61ea3d0798f21e23c0778ee ++
      wordBlock 11 60 0x4fa9f13da7a4f29e13ba764ea9d139a724e29c137a6e4da9b135a6a4d29a133a664ca99131a624c29612ba564aa95129a524a294127994326648c899031e638c698c316628c498830e618c2984306608c0980 ++
      wordBlock 11 60 0x60cc1582303604c05802ff5fcbf57e2fb55aab155aaa552aa153aa654aa9151aa2542a814fa9e53aa714da9a532a614ba9652aa5149a92522a4147a8e51aa3145a8a512a2143a8650aa1141a82502a013fa7e ++
      wordBlock 11 60 0x684d05a033f67ccf59e33b674ce59c33766ccd59a333664cc59832f65ccb59632b654ca59432764cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c2584307 ++
      wordBlock 11 60 0x6fcdf5be37b6f4de5bc3776ecdd5ba3736e4dc5b836f6dcdb5b636b6d4da5b43676ccd95b23636c4d85b035f6bcd75ae35b6b4d65ac3576acd55aa3536a4d45a834f69cd35a634b694d25a434768cd15a2343 ++
      wordBlock 11 60 0x1522b0558a214828c508a514c2784e8991342504989c1362604b89612a2484888e11a2404788c0460881082004a0900f81e0360680b81603a0700c0190060080080000a011c438770ce15c2383704e05c037f ++
      wordBlock 11 60 0x24a4889091a232588b095e2ba580af95c2b6568ac9582ae558aa93025e4b89692c2564a89492023e4748f11c2364608b91622a450899122224408790e21a2c8588ae15a2c0578a814e2804f8b616a2d0598aa ++
      wordBlock 11 60 0x49a8bd172294508b51622b45489d1322544888910a2043e8790e9532a8548a895029e538a614d296528a414928e518a214328a504a11332684fca013e2784ec9e93a2724e09b93526c4c8989232484a093926 ++
      wordBlock 11 60 0x5acb555e2b9570add5f2bd574aed58ab556cad159ab255eac15725b4b89652d2514a494127a534a892d252434849252424748a911232404828fd1ea3e4788ed1d2394708dd1b2354688c919a3046288d2624e ++
      wordBlock 11 60 0x8cb19178af25e0bb5762eb5debb9752e95d0b9d732e55c0b7d6f2dd5b8b6d6d2d95b0b5d692d45a6b45672cd598b2d652d059eb25642c658ab1161ac7582b01612bf5f0bdd7b2fa5f2bd57a2f35c8b8d712e1 ++
      wordBlock 11 60 0x9872f65e4bb9752e25ccb696f2d65a4b29672c6584be97f30260caf95d2764e49a9372624cc9792d24e4949492b2424749191f2364448790b21a41c8491723244c8a90520637c6e8db1b235c6a8d11a633c66 ++
      wordBlock 11 60 0x94f29a524a594728a504a193f27a3fc7e8f91f63c4799011ea3dc778ed1d23ac738e51c238cf09e33be774eb9d53b276cdb9b53666c4d59a935a6bcd39a532a65ccd99934268ccf99d326644c498b31a63cc2 ++
      wordBlock 11 60 0xda1cc3906b0d41a4340700e21bc370670cc18c310650c81843005f0bc1742e05b0b41642a0530ae1602b0550a41440080000a010018029d13a6724e59cd39e714e39bd37e6ecdc9c1386564ad9552ae54ca8 ++
      wordBlock 11 60 0x3ba770ed9da3b2760eb9d63aa6a0d39a634a690d19a2342750e99d23a2740e799e33a680cf99c336660cb99a332658ca87f0fc1ec3d07d0f822c450780f22244408710c1d83b8750e8208418811002144206c ++
      wordBlock 11 60 0x414825041f03de7b0f59ee3da724e41cb394734e71cc38e718e29c4386708e09c037c6f4df9bc3766e8dc9b33686dcdc1b636a6c0d79b23626b0d59ae35a7a0f39e63ca7a8f49e43c66a8d49e23c2780ef9de ++
      wordBlock 11 60 0x722e41c7b8b714e25c738d71897d3025e4ba93d282534a894928a03404805001ff3fc81903a054087f4fe1fb3f47e0fc9f73ec7d4fa1f33e48710da1a4328610b9f14288590aa1142083d0720d41884d0920b ++
      wordBlock 11 60 0x770ee5db3b7768ed5ea3d57a6f45e93cf7a0f35e73cc760ec5d7bae766ec9d63ad756ea5d53a7750e99d2ba3748e79d03a2742e7de43c7796f25e53c678af11ce39d736e69e13c372ee59ca395732e61c9393 ++
      wordBlock 11 60 0x7d0f99f3be47cafb9f7bf17e0f8df144688f1162244288712e254418811262443f8790fa1ec3b8690ce1d4398630ca1c43786b0da1842f7c0f85efbde7b8f75ed3db7b2f61eb3d7782f01dfbbe778ef5dd3bb ++
      wordBlock 11 60 0x8390760d41b8330621041e83f05a0bc1482b04a09c1082313e2744d89914e294508a300a01c05808ff5fe401800ff9ffc0c81b03e073fa7f6fe5fc40b81501a03c09810fddfb3ed7d8fd5fa3f37e4fadf4bea ++
      wordBlock 11 30 0x214c2a85b0ba13c288570b211c2484308a12c268c31822f45f8c718a2e45d8b31622b4578b716a2ac54).toArray

theorem row1827_length : List.length AlphaIrreducible18Expanded.m1827.bad = 1290 := by decide +kernel

theorem row1827_window0 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 0 100 = true := by decide +kernel

theorem row1827_window1 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 100 100 = true := by decide +kernel

theorem row1827_window2 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 200 87 = true := by decide +kernel

theorem row1827_window3 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 287 70 = true := by decide +kernel

theorem row1827_window4 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 357 59 = true := by decide +kernel

theorem row1827_window5 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 416 53 = true := by decide +kernel

theorem row1827_window6 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 469 48 = true := by decide +kernel

theorem row1827_window7 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 517 44 = true := by decide +kernel

theorem row1827_window8 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 561 41 = true := by decide +kernel

theorem row1827_window9 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 602 39 = true := by decide +kernel

theorem row1827_window10 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 641 36 = true := by decide +kernel

theorem row1827_window11 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 677 35 = true := by decide +kernel

theorem row1827_window12 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 712 33 = true := by decide +kernel

theorem row1827_window13 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 745 32 = true := by decide +kernel

theorem row1827_window14 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 777 30 = true := by decide +kernel

theorem row1827_window15 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 807 29 = true := by decide +kernel

theorem row1827_window16 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 836 28 = true := by decide +kernel

theorem row1827_window17 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 864 28 = true := by decide +kernel

theorem row1827_window18 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 892 27 = true := by decide +kernel

theorem row1827_window19 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 919 26 = true := by decide +kernel

theorem row1827_window20 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 945 25 = true := by decide +kernel

theorem row1827_window21 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 970 25 = true := by decide +kernel

theorem row1827_window22 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 995 24 = true := by decide +kernel

theorem row1827_window23 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1019 23 = true := by decide +kernel

theorem row1827_window24 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1042 23 = true := by decide +kernel

theorem row1827_window25 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1065 22 = true := by decide +kernel

theorem row1827_window26 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1087 22 = true := by decide +kernel

theorem row1827_window27 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1109 22 = true := by decide +kernel

theorem row1827_window28 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1131 21 = true := by decide +kernel

theorem row1827_window29 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1152 21 = true := by decide +kernel

theorem row1827_window30 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1173 20 = true := by decide +kernel

theorem row1827_window31 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1193 20 = true := by decide +kernel

theorem row1827_window32 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1213 20 = true := by decide +kernel

theorem row1827_window33 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1233 19 = true := by decide +kernel

theorem row1827_window34 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1252 19 = true := by decide +kernel

theorem row1827_window35 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1827.bad alpha1betaModes.m1827.bad row1827_addresses 1271 19 = true := by decide +kernel

theorem row1827 : Scalars.Receipt GateBits.models[1]! 1827 alpha1betaModes.m1827.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible18Modes.m1827) (expanded := AlphaIrreducible18Expanded.m1827.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1827_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible18Book.complete1827
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1827_window0 row1827_window1) row1827_window2) row1827_window3) row1827_window4) row1827_window5) row1827_window6) row1827_window7) row1827_window8) row1827_window9) row1827_window10) row1827_window11) row1827_window12) row1827_window13) row1827_window14) row1827_window15) row1827_window16) row1827_window17) row1827_window18) row1827_window19) row1827_window20) row1827_window21) row1827_window22) row1827_window23) row1827_window24) row1827_window25) row1827_window26) row1827_window27) row1827_window28) row1827_window29) row1827_window30) row1827_window31) row1827_window32) row1827_window33) row1827_window34) row1827_window35); rw [row1827_length]; exact h))

def row1837_addresses : Array Nat := (wordBlock 9 60 0x33998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a44219084622108803e1e0e8701a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x6ab51a6c461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a848a411e8e3f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d268 ++
      wordBlock 9 60 0xc05c2c130905428110803c1d2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231082c12070280c01fefe7ebf1f6fa7cbe1eef66cb61aed6 ++
      wordBlock 9 60 0x41144a04f27134984b2511c8c49241148843211c4e06f371b4d86b351a4d06733194c86331184c05f2f174b85b2d15cac592c154a853290ec7441200fc7c3d1e06c3419 ++
      wordBlock 9 60 0x853e1f2f67bbedf4f077bcde4f57a3c59ace63315a4d16833d96cc63b2192ca5a2d96aae57ac966b1582a956a9542b15aa7532954881402311a8a45a21128643a150883 ++
      wordBlock 9 60 0x198c872381b8d86a34148a04e26128906230158a85e2e168b2dd6fb65b6d169b55aecd67b2596c161b158ebd5fae576b358add6aaf56aad52e1098441e0d0f87436190b ++
      wordBlock 9 60 0x4da6932984ba592a944fa793a9c30980be5e2e970b65a2c960ae562a950a652289409e4e26930964a239189248229108642389c0de6e369b0d66a33998d26832990c662 ++
      wordBlock 9 60 0x9c4de6b3699cd26531984be5d2d7bbd9f4fb7c3e5d2e876bb9d6ec75399ceda6db91cae271b81c2dc6eb7dbcb55a2d960b157ab964b3542a558ad55aa946a250a812692 ++
      wordBlock 9 27 0x542a353a95329b4fa752a9748a4d128b46a3d0a8740a0cfe7d3d9e4ee7539).toArray

theorem row1837_length : List.length AlphaIrreducible18Expanded.m1837.bad = 507 := by decide +kernel

theorem row1837_window0 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1837.bad alpha1betaModes.m1837.bad row1837_addresses 0 100 = true := by decide +kernel

theorem row1837_window1 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1837.bad alpha1betaModes.m1837.bad row1837_addresses 100 100 = true := by decide +kernel

theorem row1837_window2 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1837.bad alpha1betaModes.m1837.bad row1837_addresses 200 87 = true := by decide +kernel

theorem row1837_window3 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1837.bad alpha1betaModes.m1837.bad row1837_addresses 287 70 = true := by decide +kernel

theorem row1837_window4 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1837.bad alpha1betaModes.m1837.bad row1837_addresses 357 59 = true := by decide +kernel

theorem row1837_window5 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1837.bad alpha1betaModes.m1837.bad row1837_addresses 416 53 = true := by decide +kernel

theorem row1837_window6 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1837.bad alpha1betaModes.m1837.bad row1837_addresses 469 38 = true := by decide +kernel

theorem row1837 : Scalars.Receipt GateBits.models[1]! 1837 alpha1betaModes.m1837.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible18Modes.m1837) (expanded := AlphaIrreducible18Expanded.m1837.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1837_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible18Book.complete1837
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1837_window0 row1837_window1) row1837_window2) row1837_window3) row1837_window4) row1837_window5) row1837_window6); rw [row1837_length]; exact h))

def row1845_addresses : Array Nat := (wordBlock 10 60 0x1986519063188611805f1785d1705b16859160571582a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e47d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8691a067 ++
      wordBlock 10 60 0x5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a56542505404fd304bd2e4b52c4ad2a4a52849d264952448d224852047d1e ++
      wordBlock 10 60 0x6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e ++
      wordBlock 10 60 0x8821f87a1d8721b86a198621785a158521384a118420f83a0d8320b82a0982207819da765d875dd6755d474dd2745d073dce735cc72dca725c871dc6715c470dc2705c06fdbe6f5bc6edba ++
      wordBlock 10 60 0xc82c0aed9b62d7b5ad5b52d3b4ad1b42cfb3acdb32cbb2ac9b22c7b1ac5b12c3b0ac1b02bfafaaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea769ca6e9a8a22789a258922388a21 ++
      wordBlock 10 60 0x3ccf23c4f03a0e7398e5378dc374db368d9360d7350d3344d21344c1445013c4e1284b124480d4340ec3c0e8390e0370d85515053148431043f110421003e0f447118450c4300bc2e0b433 ++
      wordBlock 10 60 0x4591444d15449114410f4290941d054210641103409013e8f93f0fb4892147d204791d4711b469194310b4390d400ff3f8fd3bcee3a8eb3a4ed3b0e438ce0388e137cd6354f83dcf43d8f5 ++
      wordBlock 10 60 0x6a5aa6a1a16759e6b9af6b5a669da5691a36899f6818860d8961987615845b96d5bd6b5b16a5a5605755a565615795f56d5c56157559554e9394f93d4f13b4cd344c9314e1374d93546117 ++
      wordBlock 10 60 0x7b5ec7ade3789e4785df781db771de7759b6699965596651936498d63d8e6318a62d9c66197641915f5795e9785c171605825fd805f97c5ed775d5765d1725cd675996559163589686b1ab ++
      wordBlock 10 60 0x9ea7c9e698a5e99a5a92a4e91a428fa3a95a5289a2287a2e8aa1a85a0a809fe819f67e9de7880a037f9ff806007d9f77a5ea7a1e7795e6812057f1fd7e5f87e9fb7d1f57c9f07b9f37c5ef ++
      wordBlock 10 60 0x2148420c821fc7ec831fc7b1dc731bc5716c671ac6317c4f14c1f12c4311c3f0ec330dc2309c2b0bc1b05af2bbadeb8aceb6ad6b4af6baae6b2ac6b0abe9aa6e9fa7a9ca768da3284a0e7b ++
      wordBlock 10 60 0x324ca320c7318c4314ae2b4b02bcc02fcc12f8bd2f0bb2e8aa2a4ab2b0952509324891240a5298a829c8f2388922c88228872348c290a3284a2274a02709f26c9e26899260972588120086 ++
      wordBlock 10 60 0x50d0a42507421064150440d0240522485204751f4791c46d1a464fe3f5003fd1845d1445913455124451043cfc3ecfa3e50c42d0e434b62d4b82e4b72d0b3330cb33cd0338cd2c8b130cc2 ++
      wordBlock 10 60 0x5b9956599365192671916419a66d9963d8d6398c6298b65d985996859d6459563589836258861d86615845756156d5c581595695f5795454d525455053d4e5354c52d495294851d4651544 ++
      wordBlock 10 60 0x9324892e4791a458ba308be2d8ae2c8c6328a62a5e57a5e1826057f6017e5d9775d5745cd725f5705c57b5f1a16bdae6b5a067dab6b1aa6a5a86759e699a569da4689a35b56f5ad6c5a969 ++
      wordBlock 10 60 0x9da7597a6097e5d9ca749ce719b26a9ae699c26f9b66e966589725b96a5695e6799a659a2639925495643912429063f9025294e3d8fa3b8f23a8e650946378e2368d6338d24e93e4a93649 ++
      wordBlock 10 51 0x2f0bc6eebbeecbb703c1302c06ffc02fdbfaebbeefabf2f9be2f6bdef2bcef4bd6e9baae5b92e7ba2e3b8ae1b82e6b7edeb76dcb6edaa769ca6a9ba7a9f98a61).toArray

theorem row1845_length : List.length AlphaIrreducible18Expanded.m1845.bad = 1071 := by decide +kernel

theorem row1845_window0 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 0 100 = true := by decide +kernel

theorem row1845_window1 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 100 100 = true := by decide +kernel

theorem row1845_window2 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 200 87 = true := by decide +kernel

theorem row1845_window3 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 287 70 = true := by decide +kernel

theorem row1845_window4 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 357 59 = true := by decide +kernel

theorem row1845_window5 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 416 53 = true := by decide +kernel

theorem row1845_window6 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 469 48 = true := by decide +kernel

theorem row1845_window7 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 517 44 = true := by decide +kernel

theorem row1845_window8 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 561 41 = true := by decide +kernel

theorem row1845_window9 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 602 39 = true := by decide +kernel

theorem row1845_window10 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 641 36 = true := by decide +kernel

theorem row1845_window11 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 677 35 = true := by decide +kernel

theorem row1845_window12 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 712 33 = true := by decide +kernel

theorem row1845_window13 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 745 32 = true := by decide +kernel

theorem row1845_window14 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 777 30 = true := by decide +kernel

theorem row1845_window15 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 807 29 = true := by decide +kernel

theorem row1845_window16 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 836 28 = true := by decide +kernel

theorem row1845_window17 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 864 28 = true := by decide +kernel

theorem row1845_window18 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 892 27 = true := by decide +kernel

theorem row1845_window19 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 919 26 = true := by decide +kernel

theorem row1845_window20 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 945 25 = true := by decide +kernel

theorem row1845_window21 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 970 25 = true := by decide +kernel

theorem row1845_window22 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 995 24 = true := by decide +kernel

theorem row1845_window23 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 1019 23 = true := by decide +kernel

theorem row1845_window24 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 1042 23 = true := by decide +kernel

theorem row1845_window25 : Scalars.locatedWindow AlphaIrreducible18Expanded.m1845.bad alpha1betaModes.m1845.bad row1845_addresses 1065 6 = true := by decide +kernel

theorem row1845 : Scalars.Receipt GateBits.models[1]! 1845 alpha1betaModes.m1845.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible18Modes.m1845) (expanded := AlphaIrreducible18Expanded.m1845.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1845_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible18Book.complete1845
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1845_window0 row1845_window1) row1845_window2) row1845_window3) row1845_window4) row1845_window5) row1845_window6) row1845_window7) row1845_window8) row1845_window9) row1845_window10) row1845_window11) row1845_window12) row1845_window13) row1845_window14) row1845_window15) row1845_window16) row1845_window17) row1845_window18) row1845_window19) row1845_window20) row1845_window21) row1845_window22) row1845_window23) row1845_window24) row1845_window25); rw [row1845_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts35
