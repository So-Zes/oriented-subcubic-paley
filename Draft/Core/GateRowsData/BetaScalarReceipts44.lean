module

public import Draft.Core.GateRowsData.BetaIrreducible5Book
public import Draft.Core.GateRowsData.BetaIrreducible5Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts44

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2604_addresses : Array Nat := (wordBlock 11 60 0xc6188308600be1782e85c0b61682c8580ae1582a8540a61482885009e1382684c0961282484807a0f01a8340660c81883005e0b81682c0560a80d81a01e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x2564a89492824e498929242464889092023e4788e91c2364685d8ba1722e05b8b616a2d0598b21622c0578ae15a2b0558aa1522a0538a614a2903a8740e61c8388700de1b83686c0d61a8348680ce19832864 ++
      wordBlock 11 60 0x326648c899031e638c698c316628c498830e618c2984306608c09802fe5f8be97c2f65e8bc9782ee5d8ba9742e65c8b89702de5b8b696c2d65a8b49682ba570aa9542a6548a895029e538a694c2965289c938 ++
      wordBlock 11 60 0x44087d0f21d43886d0d21943085d0b21542884d0921142083d0720d41882d051b836e6d8da9b43666c8d89b035e6b8d69ac3566a8d49a834e698d29a4346688d09a033e678ce99c336668cc99832e658ca994 ++
      wordBlock 11 60 0x63ec798eb1c636c698cb1862ec598ab14626c4988b005febf97eafc5f6be97caf85eebd97aaf45e6bc978aec5d6ba974ae84708dd1b2354688cd192314608bd1722d4588ad1522945089d1322544888d11221 ++
      wordBlock 11 60 0x7bef79eebdc7b6f69ecbd87aef59eabd47a6f49e8bd079ed29a4b4868ed19a2b44686d09a0b4067ecf99eb3c676ce99cb3866ecd99ab34666cc998b3065ecb996b2c656ca994b2864ec9992b24646c8990b20 ++
      wordBlock 11 60 0x8570aa14c2884f09a12c2484708a10c2083f07a0ec1c83706a0cc1882f05a0ac1482704a08c1081f03a06c0c81702a04c0880f01a02c0480700a00c007feff9febfc7f6fe9fcbf27e2fb9f6be47c6f89f0be0 ++
      wordBlock 11 60 0x9572aa54ca894f29a52ca494728a50ca093f27a4ec9c93726a4cc9892f25a4ac9492724a48c9091f23a46c8c91722a44c8890f21a42c8490720a40c3c8770ea1cc3886f0da1ac348670ca18c3085f0ba16c2c ++
      wordBlock 11 60 0x1081e83c0770f21d84a0931242384788d11822c450831042043f07d1001fc3e07b08c11c1b0370720e01d83a0540ac1702f05a0b0140290320600b01702204009013028054010030000040280495f2ba56cac ++
      wordBlock 11 60 0x2664c89893025c4bc9692c23a4708d11b23c47c8b91622a4508c9182264488710d214424841072224408790c216414831042064084c898146288508a013e2784e89c1362684b89612a2444808911021c43085 ++
      wordBlock 11 60 0x38a710e19c2382700df9e93d079cf31e03c2794f21e33c4770ed9d93b474ce91d53a8744e81cd394724e59cc39c73cdf1bd3746f0dd9b92cc59cac1592ae558ad95a29a530a594a29e538a494826c4dc9a135 ++
      wordBlock 11 60 0x586b0960abe57ab015fabc576b4d692d05a2b2965acc59aae55d20540880d012013f67e8fc9f83e27c104a0840c81d001ff3fc7f4fe1f73ec7d4fa1f33e47bcf71ea3d67b4f61df3bc774ec1d73ac71ce41c6 ++
      wordBlock 11 60 0x744e79ceb98732e69cbb9672ae71cdb0b618c4187b0e61ac1181b0a612c2183b0660ac05812ee5daba5742ea5c6b8970ade5bab596bad85cab9173ae65c0b7d6cada5b8b6d6aad459cb3d63ac658ab25642c4 ++
      wordBlock 11 60 0x7baf81efbda7b2f6dee3d17a4f3de83d47a6f31e5bc878ef11e1bc2782f01dfbce79af29e4bc678aef9debbc776ec1d7bac756ea9d4ba874ee99d2ba073eee9dcbb876eed9dabb4766ec9d8bae75ae91d1ba1 ++
      wordBlock 11 60 0x8db1b235c6a8d31a233c648c717a2ec5c8b71622bc568ab15229c528a314227c4c89713a26c4488718a30c608bf16a2cc4a89312223c4688b10a20c4087f0fa1ebf77f0fc1f7beb7d4fb1f4bd87aef55eb3de ++
      wordBlock 11 60 0xa85502a1d41a9d53ea6d4ca8d51e9fd3ea6f4e29b535a694ce9852fa7b4f29dd3aa734ca98d2ea5b4b295d26a4b49291d2aa534a293c7c8f71ea3cc788ef1d239c728e319a32c808ff1fa3ec768eb1c237c6e ++
      wordBlock 11 60 0x188308690d41a6300608bf17c2f45e0cf19c334660cb194324688d008a1102184207e0f8208400580b41582a05c0bc13027048094118220400840f01f03a0700080000801401003aa3542a4549a9752aa2545 ++
      wordBlock 11 60 0x27a4f09d13b23446c8f91e2384747f8fe2024007e8fc1f63e87c0f91e23c0790f31ee3d8778f51e83b4770eb1d43b0728e41d23a0738e31c4384700df1bc3986e8dc1b6320638d91b43606b8d61aa318628c3 ++
      wordBlock 11 60 0x486915232664ca99131a624c29812fa5e4ba90920a3f48096d2e25a4b29612ba564aa95129a524a09451f23d4768e91e2392ca590af9612c0578b1962296528a794e29a530a394628a510a19422805049f93e ++
      wordBlock 11 60 0x520a4d4929452aa7d4f29d538a3146a8e51ea2d4527b4f49dd3ca78512a2143a864ec9d542a84504a0d3a2734e49c138a815009fd3f27d4f89bd3726d4d89ad3524f49c93534a684ce92d2624a49292123a44 ++
      wordBlock 11 60 0x6bad71adb626c2d7db03596b4d61abb566aad51a9b526a2d41a7b4e69ad2da62f05deba1752e955cab5562b856eaa5552ab56cad55a2b3550a9d592b1560abd52aa6534a6d512a1540a9151a9752ca654c291 ++
      wordBlock 11 60 0x7bef75ef3d079ef4dea3d17a4e35c7394726e31c5b8a712e1dc4392722e19c2b8f720e0dc2381704da9b4b806fedf5bf37c6f6de9bcb686cedddbc3736e8dd9bab726e2dc1b7b656ccdb1b736b6dad91b1b5e ++
      wordBlock 11 60 0x9c938e714d69af2f25ecbb9753526acd19a134e694cf99d336664c999132e654b897331a63cc59892da5bcc2987306604bf97d2ce594b59692c258bf67eafd1f9be87ccf9df2bda7b2f71edbd57acf61ebbe0 ++
      wordBlock 11 60 0xa2944e89511a3d4768850fa0941681d02a1d43680d00a194268450ba1541e834f79ed3d67a4fb9f53e67c4ff9fd3f67e4e09c337a6fcdd9b93ca79cf19e136a6dcee9df3b6764d89b33aa75ce79cd3a6744e5 ++
      wordBlock 11 12 0xa3946e90d22a3f4828d519a2f45a8c515).toArray

theorem row2604_length : List.length BetaIrreducible9Expanded.m2604.bad = 1452 := by decide +kernel

theorem row2604_window0 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 0 100 = true := by decide +kernel

theorem row2604_window1 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 100 100 = true := by decide +kernel

theorem row2604_window2 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 200 87 = true := by decide +kernel

theorem row2604_window3 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 287 70 = true := by decide +kernel

theorem row2604_window4 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 357 59 = true := by decide +kernel

theorem row2604_window5 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 416 53 = true := by decide +kernel

theorem row2604_window6 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 469 48 = true := by decide +kernel

theorem row2604_window7 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 517 44 = true := by decide +kernel

theorem row2604_window8 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 561 41 = true := by decide +kernel

theorem row2604_window9 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 602 39 = true := by decide +kernel

theorem row2604_window10 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 641 36 = true := by decide +kernel

theorem row2604_window11 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 677 35 = true := by decide +kernel

theorem row2604_window12 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 712 33 = true := by decide +kernel

theorem row2604_window13 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 745 32 = true := by decide +kernel

theorem row2604_window14 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 777 30 = true := by decide +kernel

theorem row2604_window15 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 807 29 = true := by decide +kernel

theorem row2604_window16 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 836 28 = true := by decide +kernel

theorem row2604_window17 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 864 28 = true := by decide +kernel

theorem row2604_window18 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 892 27 = true := by decide +kernel

theorem row2604_window19 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 919 26 = true := by decide +kernel

theorem row2604_window20 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 945 25 = true := by decide +kernel

theorem row2604_window21 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 970 25 = true := by decide +kernel

theorem row2604_window22 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 995 24 = true := by decide +kernel

theorem row2604_window23 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1019 23 = true := by decide +kernel

theorem row2604_window24 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1042 23 = true := by decide +kernel

theorem row2604_window25 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1065 22 = true := by decide +kernel

theorem row2604_window26 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1087 22 = true := by decide +kernel

theorem row2604_window27 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1109 22 = true := by decide +kernel

theorem row2604_window28 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1131 21 = true := by decide +kernel

theorem row2604_window29 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1152 21 = true := by decide +kernel

theorem row2604_window30 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1173 20 = true := by decide +kernel

theorem row2604_window31 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1193 20 = true := by decide +kernel

theorem row2604_window32 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1213 20 = true := by decide +kernel

theorem row2604_window33 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1233 19 = true := by decide +kernel

theorem row2604_window34 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1252 19 = true := by decide +kernel

theorem row2604_window35 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1271 19 = true := by decide +kernel

theorem row2604_window36 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1290 19 = true := by decide +kernel

theorem row2604_window37 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1309 18 = true := by decide +kernel

theorem row2604_window38 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1327 18 = true := by decide +kernel

theorem row2604_window39 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1345 18 = true := by decide +kernel

theorem row2604_window40 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1363 18 = true := by decide +kernel

theorem row2604_window41 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1381 17 = true := by decide +kernel

theorem row2604_window42 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1398 17 = true := by decide +kernel

theorem row2604_window43 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1415 17 = true := by decide +kernel

theorem row2604_window44 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1432 17 = true := by decide +kernel

theorem row2604_window45 : Scalars.locatedWindow BetaIrreducible9Expanded.m2604.bad beta1betaModes.m2604.bad row2604_addresses 1449 3 = true := by decide +kernel

theorem row2604 : Scalars.Receipt GateBits.models[3]! 2604 beta1betaModes.m2604.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible9Modes.m2604) (expanded := BetaIrreducible9Expanded.m2604.bad)
    (ids := BetaPrefixes.p331) (addresses := row2604_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible9Book.complete2604
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2604_window0 row2604_window1) row2604_window2) row2604_window3) row2604_window4) row2604_window5) row2604_window6) row2604_window7) row2604_window8) row2604_window9) row2604_window10) row2604_window11) row2604_window12) row2604_window13) row2604_window14) row2604_window15) row2604_window16) row2604_window17) row2604_window18) row2604_window19) row2604_window20) row2604_window21) row2604_window22) row2604_window23) row2604_window24) row2604_window25) row2604_window26) row2604_window27) row2604_window28) row2604_window29) row2604_window30) row2604_window31) row2604_window32) row2604_window33) row2604_window34) row2604_window35) row2604_window36) row2604_window37) row2604_window38) row2604_window39) row2604_window40) row2604_window41) row2604_window42) row2604_window43) row2604_window44) row2604_window45); rw [row2604_length]; exact h))

def row2610_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c711c06f1b86d1b06b1a8691a06713c4e1344c12c4a1244811c461144410c42104400fc3e0f43c ++
      wordBlock 10 60 0x461174591545113449114410f438ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc ++
      wordBlock 10 60 0x759d5751d3749c6715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b04e1374d9354d1334c9314c12f4b92d4b12b4a9294a1274992549123489214811f4791d4711b46919 ++
      wordBlock 10 60 0x9565494e529465093e4e9364c92e4a9264891e469164490e42906408fe3e8f63c8ee3a8e6388de368d6348ce328c5ed7b1eb7a9e97a1e7799e5791e3789e1781df779dd771db769d9761d7 ++
      wordBlock 10 60 0xac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea769ca6e9aa6698a5e96a5694a4e929c6709be6e9b66c9ae6a9a66899e669966498e629866097e5e9765c96e5a9665895e56 ++
      wordBlock 10 60 0x801f09426090230a42a09c280741e0380d05c180581505013048110400f02c0c01003018050b82d0cc340c8310dc380d8350bc300b02b06c1c06819020070240a0040000ab6ad6b4aceb2 ++
      wordBlock 10 60 0x2acaa2a4a829c9f280c332cca324c831cc6314c4300bf308c12c4b0284a22709b260972749e26899258952505d1705b1685915c58158661946418c621846017c5e15053148511405508422 ++
      wordBlock 10 60 0x6258861d8b619854250841d054190440d02404f83e8f93dcf53d8f43c8f342d0a4350c400ff3f8fd3ecfc3c4f03bcee3b4b92e0b72d8b52d0b32c8be2f0bd2ecba2bca3290a6294ae2b4ac ++
      wordBlock 10 60 0x745d0729c972dce73dcd731c871db36c9b06c5ba6e1bb6e5b56ddb66d1a669da5691a26a9ab6a5a868dad6b1ae6bd97659986659e67d9d6719b6698d6318f639a0685926559464d916418a ++
      wordBlock 10 60 0x93a4490e398e2378da358d2338c632946509364c92e4a926479164891a42906408fe3e8ee3d8f23a8922387a1d8721b86a19862178c22f89a258ba2d8b22b8aa298a2278821f88a2185616 ++
      wordBlock 10 60 0xc7715c5312c4f19c6316c5f0bc3f0ec330dc2b09c1f08c1b10c46fdbf301c02ffbfa8ca3683a0a81a027f9fa7d9f27b9ea799e291a428ea3e89a228ba2a87a1a85a12759d2739de769ca4f ++
      wordBlock 10 60 0x4c0d0381805c0c02c2f0c02d0b8330d0320c4370e0360d42b0b0090280801c270a0260942408c220842007c2a0a41d07803010060141a0641c06c0000801c831fc1704c0f02c6b1cc6f1e ++
      wordBlock 10 60 0x288a12f8b92e0b72d8b52d0b32c8bb2e8bc2f49f280b02c48c23493248912408a22c8e23c891ec791e07a21c882188521083208802047f1f87c1f4771d8751d0731c8110481003c1505814 ++
      wordBlock 10 60 0x5714a52d4c5394d5254851d4654d595615655d55551445155053d525453f4f941501435093d4f13b4e9392b8ad2b0ab2a8a92a0a72bca428ca6294c3304c2300bf32cca324c831cc6314c4 ++
      wordBlock 10 60 0x7c1f17e1f77bdee6d5b76d1b66c9b16cdb06edba6e1b95ad6c5a56a5a16f5c16d5b9675c9715d1735fd805f97d5ed7c60981611835916359965585625e5785dd7a5d97556d5a5815f5795d ++
      wordBlock 10 60 0x9023f8fa3b8f63a8f24f93a398e2378da358ce328d2319364c92e4a9264891e4591a1484e0a8260881e0e8360c82e06815fb7f20480e02806007fdfe7f6128461083df97e9f67d5f37c9f4 ++
      wordBlock 10 60 0xb92e3b86e2bcefbbeaf8be6f7bdaf4bd6f2bc2f1b72dbb6ad9b62d7b36ceb5ad5b52d3b32cbb2ac9b1ac5b22c7b4ad1b3ed0b06c2b12c3b02bfafabdaf2b9ae2bbaeab7912439465090a41 ++
      wordBlock 10 15 0x2efbbaedbb2ebbaae7ba6e8b9ae5b82dfb76de).toArray

theorem row2610_length : List.length BetaIrreducible5Expanded.m2610.bad = 1095 := by decide +kernel

theorem row2610_window0 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 0 100 = true := by decide +kernel

theorem row2610_window1 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 100 100 = true := by decide +kernel

theorem row2610_window2 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 200 87 = true := by decide +kernel

theorem row2610_window3 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 287 70 = true := by decide +kernel

theorem row2610_window4 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 357 59 = true := by decide +kernel

theorem row2610_window5 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 416 53 = true := by decide +kernel

theorem row2610_window6 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 469 48 = true := by decide +kernel

theorem row2610_window7 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 517 44 = true := by decide +kernel

theorem row2610_window8 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 561 41 = true := by decide +kernel

theorem row2610_window9 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 602 39 = true := by decide +kernel

theorem row2610_window10 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 641 36 = true := by decide +kernel

theorem row2610_window11 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 677 35 = true := by decide +kernel

theorem row2610_window12 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 712 33 = true := by decide +kernel

theorem row2610_window13 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 745 32 = true := by decide +kernel

theorem row2610_window14 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 777 30 = true := by decide +kernel

theorem row2610_window15 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 807 29 = true := by decide +kernel

theorem row2610_window16 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 836 28 = true := by decide +kernel

theorem row2610_window17 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 864 28 = true := by decide +kernel

theorem row2610_window18 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 892 27 = true := by decide +kernel

theorem row2610_window19 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 919 26 = true := by decide +kernel

theorem row2610_window20 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 945 25 = true := by decide +kernel

theorem row2610_window21 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 970 25 = true := by decide +kernel

theorem row2610_window22 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 995 24 = true := by decide +kernel

theorem row2610_window23 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 1019 23 = true := by decide +kernel

theorem row2610_window24 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 1042 23 = true := by decide +kernel

theorem row2610_window25 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 1065 22 = true := by decide +kernel

theorem row2610_window26 : Scalars.locatedWindow BetaIrreducible5Expanded.m2610.bad beta1betaModes.m2610.bad row2610_addresses 1087 8 = true := by decide +kernel

theorem row2610 : Scalars.Receipt GateBits.models[3]! 2610 beta1betaModes.m2610.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible5Modes.m2610) (expanded := BetaIrreducible5Expanded.m2610.bad)
    (ids := BetaPrefixes.p33) (addresses := row2610_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible5Book.complete2610
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2610_window0 row2610_window1) row2610_window2) row2610_window3) row2610_window4) row2610_window5) row2610_window6) row2610_window7) row2610_window8) row2610_window9) row2610_window10) row2610_window11) row2610_window12) row2610_window13) row2610_window14) row2610_window15) row2610_window16) row2610_window17) row2610_window18) row2610_window19) row2610_window20) row2610_window21) row2610_window22) row2610_window23) row2610_window24) row2610_window25) row2610_window26); rw [row2610_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts44
