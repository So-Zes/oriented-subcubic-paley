module

public import Draft.Core.GateRowsData.AlphaIrreducible14Book
public import Draft.Core.GateRowsData.AlphaIrreducible14Expanded
public import Draft.Core.GateRowsData.AlphaIrreducible15Book
public import Draft.Core.GateRowsData.AlphaIrreducible15Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts28

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1341_addresses : Array Nat := (wordBlock 11 60 0xf21e03b8760ea1d0398720e21c03786e0da1b03586a0d21a0338660620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0480881001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x16a2d0598b21622c0578ae15a2b0558aa1522a0538a614a290518a21422804f89e13a2704d89a1322604b89612a250498921222404788e11a2304588a1122204388610a210418821022003f87e0fa1f03d87a ++
      wordBlock 11 60 0x2a4544a814f29c534a614b294524a414728c514a2143284504a013f27c4f49e13b2744e49c13726c4d49a1332644c49812f25c4b49612b2544a4940c618a310618c21823005f8be17a2f05d8ba1722e05b8b6 ++
      wordBlock 11 60 0x556aa954aa854ea9952aa4546614c2183304604c017f2fc5f4be17b2f45e4bc1772ec5d4ba1732e45c4b816f2dc5b4b616b2d45a4b41672cc594b21632c4584b015f2bc574ae15b2b4564ac1572ac554aa153 ++
      wordBlock 11 60 0x686d09a0b4067ecf99eb3c676ce99cb3866ecd99ab34666cc998b3065ecb996ae45c6b8970ae05beb796eadc5b6b696cad85aeb596aad45a6b4968ad059eb3966acc596ad95aab4566ac958ab055eab956aac ++
      wordBlock 11 60 0x77cef5de3bb774ee5dc3b776ced5da3b3764ec5d83af75ceb5d63ab6d6da9b4b686ced99b2b646c6d89b0b606bed79aeb5c6b6d69acb586aed59aab546a6d49a8b5069ed39a6b4c696d29a4b4868ed19a2b44 ++
      wordBlock 11 60 0x7f4fe5fc3f77ecfd5fa3f37e4fc5f83ef7dcfb5f63eb7d4fa5f43e77ccf95f23e37c4f85f03df7bcf75ee3db7b4f65ec3d77acf55ea3d37a4f45e83cf79cf35e63cb794f25e43c778cf15e23c3784f05e03bf ++
      wordBlock 11 60 0x1a8384710cb198344690d019e338668c919431c640620c61843005c0ba1943205e0be16c2d0590ac1542b8580a6150290510380680d81803205c0981402a058028040060080000101001803bff7fcff5fe3fb ++
      wordBlock 11 60 0x1f63e87c8f81ee3d87a8f01de3b8768ec1d43ac790f11d23a0738e61ca3907192724c490929222464809091f23c4248510620a41081907210408809001fe3cc7a0df1c03746f0db1b83686c8d81ae354698d6 ++
      wordBlock 11 60 0x4e89c938a6f4dc9ad32a644c698930a694d49a133a664c097d2f25c4ba9552a2534a29412924f49a9392624849292d2524748a9188d91c23a4648d11622a45c8c1142264448910f2204348710c2163f47f0fc ++
      wordBlock 11 60 0x580afd5dabc536a714d29652ea614ca93528a554929151ea4140a7f5009f93ea594b09692da574aca85502a253ea754f28e51aa3145a8a512a1542283504a2143a864f89ed3d2784f29dd3826c4da9d93aa73 ++
      wordBlock 11 60 0x6e6dc9b8b706deea9d4b8c716df5bfb7e6f8dedbd36e6dadb19632b650c9d93325640c7d95329644c8d9232163cc758db1c62cc558a313634c658c317590b1d612c1594b25632c5588b0d5f2bd574ae55c2b7 ++
      wordBlock 11 60 0x9552a6544a794d296524a194128e5149792d2564a3a7750e8dd23a2742e99d2b9f740e75ce39e736e65cd391724e41c7b9572ce5dcc393728e39c6b8a70ee25c438670ae11c1b82702e01bbb766f2de1bab74 ++
      wordBlock 11 60 0x9bd3766bcd89a133e674cd9a534669cd49ad3565b4b59692ce58cb295f2c2574ad9592ae4ec9c93f27a4dc9a933262744e79cd396664cb98d316644c7995326614c198930e604bf9752e65c4b79792ee5f4bd ++
      wordBlock 11 60 0x31e638c418930c61cc698c316628238460901242804f09a138228440961282604008210c2103d0780f81f8370760e81c03906c0cc190350680080000101001c03005006012704df9b5366714e19c938e6dcdc ++
      wordBlock 11 60 0x3ba778dc1b737a6f0dd9b536c6e8dc9b33646c0d89b435e6b8ed9dc3b4764ec1d73ac754e99d43566a8d61ad3506a4d39a634a690d11a33a4744ce99c336668d09a0330664c919332c654cb99433e678c8990 ++
      wordBlock 11 60 0x45089d1322043e87911a2244a89110a1d43886d0d2193ee7d8fa9f43e47ccf89f03de7b8f49e83da7b0f39eb3d4730e59ca392720e81cf39c734e31c738a710e19c2382700df9be3c878cf29e63c2788f01df ++
      wordBlock 11 60 0x42e8590aa1442684907a1142083906a0c41690922243482901042074148250320547e8f51f23c4768e902203404805001ff3fc7e8fc9f83fa7f0fda3446c8d519a324628e51822f45c8b51622b4548a51c237 ++
      wordBlock 11 60 0x8670ca024038630c21742f85b0b201401800c2984b12622c4187b07610c158330e61ac3185afd5fcc1181afc5f6be97cb01604c017faf45e6bc978af85eebc177af65eaba173aed5dcbb175aea5d2b9972a18 ++
      wordBlock 11 60 0x8fd1f63e47b8f51e6214418810fe15c2a8530a213c2684b09211c2284307e1041e83b0720dc1a8330620bc1682905608c1082704a1f43d8790ea1dc398710de1b43586903e0740d81902e0540981101e03405 ++
      wordBlock 11 60 0x8d318a30c648c71a233c668cb2464848f91d24e4948d9192264448b91517a2ec608bf1722dc5a8b32164248790d14a28c588af13a26c5089f15a2ac548a713225c4a89311221c4888f11a22c819011fe41c82 ++
      wordBlock 11 15 0x11e23bc728e31ba36c708df1da3ac748e71b235c6a).toArray

theorem row1341_length : List.length AlphaIrreducible14Expanded.m1341.bad = 1275 := by decide +kernel

theorem row1341_window0 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 0 100 = true := by decide +kernel

theorem row1341_window1 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 100 100 = true := by decide +kernel

theorem row1341_window2 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 200 87 = true := by decide +kernel

theorem row1341_window3 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 287 70 = true := by decide +kernel

theorem row1341_window4 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 357 59 = true := by decide +kernel

theorem row1341_window5 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 416 53 = true := by decide +kernel

theorem row1341_window6 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 469 48 = true := by decide +kernel

theorem row1341_window7 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 517 44 = true := by decide +kernel

theorem row1341_window8 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 561 41 = true := by decide +kernel

theorem row1341_window9 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 602 39 = true := by decide +kernel

theorem row1341_window10 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 641 36 = true := by decide +kernel

theorem row1341_window11 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 677 35 = true := by decide +kernel

theorem row1341_window12 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 712 33 = true := by decide +kernel

theorem row1341_window13 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 745 32 = true := by decide +kernel

theorem row1341_window14 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 777 30 = true := by decide +kernel

theorem row1341_window15 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 807 29 = true := by decide +kernel

theorem row1341_window16 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 836 28 = true := by decide +kernel

theorem row1341_window17 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 864 28 = true := by decide +kernel

theorem row1341_window18 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 892 27 = true := by decide +kernel

theorem row1341_window19 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 919 26 = true := by decide +kernel

theorem row1341_window20 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 945 25 = true := by decide +kernel

theorem row1341_window21 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 970 25 = true := by decide +kernel

theorem row1341_window22 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 995 24 = true := by decide +kernel

theorem row1341_window23 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1019 23 = true := by decide +kernel

theorem row1341_window24 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1042 23 = true := by decide +kernel

theorem row1341_window25 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1065 22 = true := by decide +kernel

theorem row1341_window26 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1087 22 = true := by decide +kernel

theorem row1341_window27 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1109 22 = true := by decide +kernel

theorem row1341_window28 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1131 21 = true := by decide +kernel

theorem row1341_window29 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1152 21 = true := by decide +kernel

theorem row1341_window30 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1173 20 = true := by decide +kernel

theorem row1341_window31 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1193 20 = true := by decide +kernel

theorem row1341_window32 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1213 20 = true := by decide +kernel

theorem row1341_window33 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1233 19 = true := by decide +kernel

theorem row1341_window34 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1252 19 = true := by decide +kernel

theorem row1341_window35 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1341.bad alpha1betaModes.m1341.bad row1341_addresses 1271 4 = true := by decide +kernel

theorem row1341 : Scalars.Receipt GateBits.models[1]! 1341 alpha1betaModes.m1341.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible14Modes.m1341) (expanded := AlphaIrreducible14Expanded.m1341.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1341_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible14Book.complete1341
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1341_window0 row1341_window1) row1341_window2) row1341_window3) row1341_window4) row1341_window5) row1341_window6) row1341_window7) row1341_window8) row1341_window9) row1341_window10) row1341_window11) row1341_window12) row1341_window13) row1341_window14) row1341_window15) row1341_window16) row1341_window17) row1341_window18) row1341_window19) row1341_window20) row1341_window21) row1341_window22) row1341_window23) row1341_window24) row1341_window25) row1341_window26) row1341_window27) row1341_window28) row1341_window29) row1341_window30) row1341_window31) row1341_window32) row1341_window33) row1341_window34) row1341_window35); rw [row1341_length]; exact h))

def row1351_addresses : Array Nat := (wordBlock 9 60 0x359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279385228138984a241188842200f8782210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x89c4a231087c3a1b0c85bb1d6ea74ba1cee672b91c6e270b69b2d86bb59aad469b49a2d067b399acc65b29929047a391a8c45a29128843a190a8441a0902803f9f8fa6c ++
      wordBlock 9 60 0x299108a4221934984a2592092462386c241d0e0602e190d0542c140980002040280c0542a0d027f3e9ecf2773a9cce26f369acd2673298cc25f1c8dc6a33188bc5a2b14 ++
      wordBlock 9 60 0x6a34da4d16632d94c9673358cc56230d84c1602fd76ba5caf97abc63b216eb85aad8f67c3c9e8ee783a9d8e674389c8de70369b8b656289409e4e2e164b4572c150aa52 ++
      wordBlock 9 60 0x2016f97bbd5e6f177bb5d6dd6db85bed96bb55a6e973b95c645219047e5b2e95cb2532a93ca24d259248e3d1d8441e1509834160501803fe09037037db8db6f375a0cf ++
      wordBlock 9 60 0x50a813e9e4ea71369a4ca612e964aa51269248958b8542a948a65b281449c4f2d164b0571c0e46c37201047c3f1e0f4743b1a8a86833188c8562c178c05a2e0100c0200 ++
      wordBlock 9 60 0xa6d32974aa4d228f46a2d1286fe7ebf1f6fa7cbe1eef67abd1e6f278bb9daf077b49a2d067b51a6ca64b399acc65ad166b258ac15eae56aa550a7562ad54a652a9146a2 ++
      wordBlock 9 27 0x5a2cf66b2d92c762b0d6ab35cadd5aab58abd82bf5eaed52a752a8d429f4e).toArray

theorem row1351_length : List.length AlphaIrreducible15Expanded.m1351.bad = 447 := by decide +kernel

theorem row1351_window0 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1351.bad alpha1betaModes.m1351.bad row1351_addresses 0 100 = true := by decide +kernel

theorem row1351_window1 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1351.bad alpha1betaModes.m1351.bad row1351_addresses 100 100 = true := by decide +kernel

theorem row1351_window2 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1351.bad alpha1betaModes.m1351.bad row1351_addresses 200 87 = true := by decide +kernel

theorem row1351_window3 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1351.bad alpha1betaModes.m1351.bad row1351_addresses 287 70 = true := by decide +kernel

theorem row1351_window4 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1351.bad alpha1betaModes.m1351.bad row1351_addresses 357 59 = true := by decide +kernel

theorem row1351_window5 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1351.bad alpha1betaModes.m1351.bad row1351_addresses 416 31 = true := by decide +kernel

theorem row1351 : Scalars.Receipt GateBits.models[1]! 1351 alpha1betaModes.m1351.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1351) (expanded := AlphaIrreducible15Expanded.m1351.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1351_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible15Book.complete1351
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1351_window0 row1351_window1) row1351_window2) row1351_window3) row1351_window4) row1351_window5); rw [row1351_length]; exact h))

def row1359_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x1dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c ++
      wordBlock 10 60 0x388e1380df378dd370db368d9360d7358d5350d3348d1340cf338cd330cb328c9320c7318c5310c3308c12449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e478 ++
      wordBlock 10 60 0x7e5f87ddf67d5f47cdf26b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6657e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d66594e7398e5390e3 ++
      wordBlock 10 60 0x9565494e529465093e4e9364c92e4a9264891e268962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881e068160480e02806007fdfe7f5fc7edfa ++
      wordBlock 10 60 0xc2f0ac2708c1f06c1704c0f02c0700bfefebf6fcbeefabe6f8bdef6bd6f4bcef2bc6f0bbeee9ce729c6709be6e9b66c9ae6a9a66899e669966498e629866097e5e9765c96e5a9665895e56 ++
      wordBlock 10 60 0x9c2809426084200a82909023088110480a02c0400c0200400050130400e03c0d0300901c0801805cb72ccaf2aca728c9f26c9724c8f22c8720c7f1ec5f16c5714c4f12c4710c3f0ec370c ++
      wordBlock 10 60 0x120471184514c521384a0d4360cc310c82b0e4380dc340c02f0b82d0b01c07418064170581507c1e06c1a17c5d1785615c54188611805c16c5a16458154411083c0f44410c400fc3e0ec3a ++
      wordBlock 10 60 0x5214950d44505422f4b52d0bc2ecba2e4b82d8b72b8ac2b4992689b26097258952f8c02fcb32c8b12c0af2a4a82789f2749c2acaa29ca5290a6288a3284a0250932485113c501344b13049 ++
      wordBlock 10 60 0x7898861d8e6358c62d8a62597661966559464d916498f6418561983611816097f6015b569585655655d4e53d404fd3e58d64589615815f5795c575555515254d505454d5314a52d4551947 ++
      wordBlock 10 60 0x8c62e8b6469163c8ee348d6368e2378ce2c8ae2889e2a8a60480e007fdfc7ee0681602805fe7f5f47cdf27e9f97e1f77d9f57bdf17c1ee7b5ec7a5eb7a9e8775de781df795e479de678de1 ++
      wordBlock 10 60 0xbcef2b82dfb86e2b7addb4ed4b4ad1b1ac5b22c7baeeabb2edb96e4b8ee7b9ae9ba2dcb6edab66d7b62d6b56d0b3eceb36cab26ccb2ec3b12c2b064490e42906408fe3e8f6398ea308be32 ++
      wordBlock 10 60 0x3c0e0340cd4750d4f52d3f4ed374cd2f4ad2748d1f46d1744c771cc6f1ac6319c1305c0f02c2708c1f06bdef6bf6fcbeafbbe6f8bc6f0bbeeec2f0ac4710c3f0ec370cc0700bfefebd6f4 ++
      wordBlock 10 60 0x8c2209c28084201344c12c5214c4a1444f140491204711845138190601e07c1c074170581506c1a0f43c10c440ec3a104421003f0f80b028130500901c0801805044120100200c0100010 ++
      wordBlock 10 60 0x44cef3b8ed3b0eb4310b43d10429094350e41d08419054090440d013a8e93a0330c8310e4370e0300bc2e0b42c0d4360ac3415c56188601845517c5d178541705b1685916026094290a824 ++
      wordBlock 10 60 0x4952248d214813c4f51f4791d4e93b4e5384dd354d9334d11b471174611a4652f4c12e4b52b4b12a4c931499274a528400ff3f8fc3f4fb3e4fa3dcf845115458f43d4f63ccf23c4f044512 ++
      wordBlock 10 60 0x7ee02805f77d9f57d1f37c9fa7e5f8745d073dce735cc771db769d9729cb721c9759d5761d7751d274dc270dc1701be6fdbc6f5c671dc4715ba6edb96e1b76d9b56d1b36c9b16c1af6b924 ++
      wordBlock 10 60 0xa7a9da729aa6e99a62acab6b1ac2abaaaafaba96a5e95a5287a1a89a2285a1283a0a92a4e81a027e9fe7d9f290a467b9ea8fa368ea328ba2a759d2799e2779da007fe06815fe7f60480dfc ++
      wordBlock 10 60 0xbe6f8bdef6bf6fcc370cc2f0ac4311c3f0ebd6f4bcef2c1f06c1305c0f02c2708bc6f0bbeeec0700bfefeaa6a8a9aa7a96a4afec0afabda86a0a8ea2af2bbae6baad2b3acab5adab8ade9f ++
      wordBlock 10 24 0xd0740d0f42cf73ccff3eceb3bce738cdf36cd734cc730ccf32cbb2fbeefa).toArray

theorem row1359_length : List.length AlphaIrreducible15Expanded.m1359.bad = 1164 := by decide +kernel

theorem row1359_window0 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 0 100 = true := by decide +kernel

theorem row1359_window1 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 100 100 = true := by decide +kernel

theorem row1359_window2 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 200 87 = true := by decide +kernel

theorem row1359_window3 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 287 70 = true := by decide +kernel

theorem row1359_window4 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 357 59 = true := by decide +kernel

theorem row1359_window5 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 416 53 = true := by decide +kernel

theorem row1359_window6 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 469 48 = true := by decide +kernel

theorem row1359_window7 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 517 44 = true := by decide +kernel

theorem row1359_window8 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 561 41 = true := by decide +kernel

theorem row1359_window9 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 602 39 = true := by decide +kernel

theorem row1359_window10 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 641 36 = true := by decide +kernel

theorem row1359_window11 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 677 35 = true := by decide +kernel

theorem row1359_window12 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 712 33 = true := by decide +kernel

theorem row1359_window13 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 745 32 = true := by decide +kernel

theorem row1359_window14 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 777 30 = true := by decide +kernel

theorem row1359_window15 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 807 29 = true := by decide +kernel

theorem row1359_window16 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 836 28 = true := by decide +kernel

theorem row1359_window17 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 864 28 = true := by decide +kernel

theorem row1359_window18 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 892 27 = true := by decide +kernel

theorem row1359_window19 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 919 26 = true := by decide +kernel

theorem row1359_window20 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 945 25 = true := by decide +kernel

theorem row1359_window21 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 970 25 = true := by decide +kernel

theorem row1359_window22 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 995 24 = true := by decide +kernel

theorem row1359_window23 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 1019 23 = true := by decide +kernel

theorem row1359_window24 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 1042 23 = true := by decide +kernel

theorem row1359_window25 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 1065 22 = true := by decide +kernel

theorem row1359_window26 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 1087 22 = true := by decide +kernel

theorem row1359_window27 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 1109 22 = true := by decide +kernel

theorem row1359_window28 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 1131 21 = true := by decide +kernel

theorem row1359_window29 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1359.bad alpha1betaModes.m1359.bad row1359_addresses 1152 12 = true := by decide +kernel

theorem row1359 : Scalars.Receipt GateBits.models[1]! 1359 alpha1betaModes.m1359.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1359) (expanded := AlphaIrreducible15Expanded.m1359.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1359_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible15Book.complete1359
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1359_window0 row1359_window1) row1359_window2) row1359_window3) row1359_window4) row1359_window5) row1359_window6) row1359_window7) row1359_window8) row1359_window9) row1359_window10) row1359_window11) row1359_window12) row1359_window13) row1359_window14) row1359_window15) row1359_window16) row1359_window17) row1359_window18) row1359_window19) row1359_window20) row1359_window21) row1359_window22) row1359_window23) row1359_window24) row1359_window25) row1359_window26) row1359_window27) row1359_window28) row1359_window29); rw [row1359_length]; exact h))

theorem row1553 : Scalars.Receipt GateBits.models[1]! 1553 alpha1betaModes.m1553.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1553) (expanded := AlphaIrreducible15Expanded.m1553.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 3 6 0x2c688).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible15Book.complete1553
    (by decide +kernel) (by decide +kernel)

theorem row1555 : Scalars.Receipt GateBits.models[1]! 1555 alpha1betaModes.m1555.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1555) (expanded := AlphaIrreducible15Expanded.m1555.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 4 9 0x561782430).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible15Book.complete1555
    (by decide +kernel) (by decide +kernel)

theorem row1561 : Scalars.Receipt GateBits.models[1]! 1561 alpha1betaModes.m1561.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1561) (expanded := AlphaIrreducible15Expanded.m1561.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 4 9 0x781562430).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible15Book.complete1561
    (by decide +kernel) (by decide +kernel)

theorem row1571 : Scalars.Receipt GateBits.models[1]! 1571 alpha1betaModes.m1571.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1571) (expanded := AlphaIrreducible15Expanded.m1571.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 6 48 0xa6baa89279a38a181f7a50c2badbec61759551349141914475c6da3ce34c2ca2481c6040).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible15Book.complete1571
    (by decide +kernel) (by decide +kernel)

theorem row1573 : Scalars.Receipt GateBits.models[1]! 1573 alpha1betaModes.m1573.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1573) (expanded := AlphaIrreducible15Expanded.m1573.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 6 51 0x2079d6dc7da3ce34c0c20401448a59a39214d14092010051030996175955122ca1c61440c2040).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible15Book.complete1573
    (by decide +kernel) (by decide +kernel)

def row1577_addresses : Array Nat := (wordBlock 7 60 0x56a94a750f9fbd78edd264a8d12140924c88f1a2c4870a0c03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 60 0xdbb356bc38f15ebf76e60b76ac57ad66ad2a9469e8d39f365c93e84c972a74dedf7e7bf5e7c77ebd1bb970d1ab266d98315cb562f ++
      wordBlock 7 6 0x39f2e3c37ee).toArray

theorem row1577_length : List.length AlphaIrreducible15Expanded.m1577.bad = 126 := by decide +kernel

theorem row1577_window0 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1577.bad alpha1betaModes.m1577.bad row1577_addresses 0 100 = true := by decide +kernel

theorem row1577_window1 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1577.bad alpha1betaModes.m1577.bad row1577_addresses 100 26 = true := by decide +kernel

theorem row1577 : Scalars.Receipt GateBits.models[1]! 1577 alpha1betaModes.m1577.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1577) (expanded := AlphaIrreducible15Expanded.m1577.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1577_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible15Book.complete1577
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1577_window0 row1577_window1); rw [row1577_length]; exact h))

def row1579_addresses : Array Nat := (wordBlock 9 60 0x31184c05f2f174b85b2d164b0572b154a85329144a042209007e3e1e8f0763a1c8e06e36158a84622108803e1e0e870361a0c8602e160a8502612058281204018080200 ++
      wordBlock 9 60 0x78180a010000a190b8542611078341609038140600ff7f3f5e2f077bb9daec75ba9d2e8739f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4d06733194c863 ++
      wordBlock 9 60 0x693419edc6db69b2df6f375b0d76a3459ccd6632d8abe5eaf176ba5c93c984b271349449241148843239186a34140a44e261289028150904c3a1c0d86830190b05c2210 ++
      wordBlock 9 60 0xe074341b0703418080380004019bcda6b33994c6612f974b6593495caa53287dbddecf57a3c9f8fa7cbe1e6ca64b218ec6622fd86c260305cae370b99c8e270359aad3 ++
      wordBlock 9 60 0x572c55aa04fab1569e4ea9d4ca5522a952a851a8938a14da6932984ba3d1c9046a31168a44a210a8443a19068240a00fe7e198c86230178b85a2c0c8602e160a0542413 ++
      wordBlock 9 42 0x245219049e4d259248e3f1e8ec72371a8cc6223178b456291089c3e1d0d892e16eb65aad12c914a2552692582cd5eb2).toArray

theorem row1579_length : List.length AlphaIrreducible15Expanded.m1579.bad = 342 := by decide +kernel

theorem row1579_window0 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1579.bad alpha1betaModes.m1579.bad row1579_addresses 0 100 = true := by decide +kernel

theorem row1579_window1 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1579.bad alpha1betaModes.m1579.bad row1579_addresses 100 100 = true := by decide +kernel

theorem row1579_window2 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1579.bad alpha1betaModes.m1579.bad row1579_addresses 200 87 = true := by decide +kernel

theorem row1579_window3 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1579.bad alpha1betaModes.m1579.bad row1579_addresses 287 55 = true := by decide +kernel

theorem row1579 : Scalars.Receipt GateBits.models[1]! 1579 alpha1betaModes.m1579.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1579) (expanded := AlphaIrreducible15Expanded.m1579.bad)
    (ids := AlphaPrefixes.p311) (addresses := row1579_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p311 AlphaIrreducible15Book.complete1579
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1579_window0 row1579_window1) row1579_window2) row1579_window3); rw [row1579_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts28
