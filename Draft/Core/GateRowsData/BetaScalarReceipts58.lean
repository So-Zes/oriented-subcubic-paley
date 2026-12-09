module

public import Draft.Core.GateRowsData.ScalarOrbit3x3214Join
public import Draft.Core.GateRowsData.BetaIrreducible19Book
public import Draft.Core.GateRowsData.BetaIrreducible19Expanded
public import Draft.Core.GateRowsData.BetaIrreducible8Book
public import Draft.Core.GateRowsData.BetaIrreducible8Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts58

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3214 : Scalars.Receipt GateBits.models[3]! 3214 beta1betaModes.m3214.bad :=
  ScalarOrbit3x3214.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible19Book.complete3214

def row3216_addresses : Array Nat := (wordBlock 11 60 0x8e118228440861082084007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480480800e01001800 ++
      wordBlock 11 60 0x28a510a19422825009f93e27a4f09d93a2724e09b93626a2e45c0b716c2d45a0b31642c4580af15c2b4560ab1542a4540a714c294520a3144284500580ae1582a8540a61482885009e1382684c09612824848 ++
      wordBlock 11 60 0x34a690d19a2342680cf99e33a670cd99a332660cb9802fe5f8be97c2f65e8bc9782ee5d8ba9742e65c8b89702de5b8b696c2d6590af95e2ba570ad95a2b2554a99522a2540a794e29a530a594a292520a3946 ++
      wordBlock 11 60 0x4ee9d93aa744e69c938a704de9b936a5a4b29612ba564aa95129a5249c930e59ca392720e39c638a710e19c2382700df9be37a6f0dd9ba3726e0db9b636a6d0d99b23626c0d79ae35a6b0d59aa3526a0d39a6 ++
      wordBlock 11 60 0x5debb976aec5d6ba974ae85ceb9972aa854ea9952aa4546a8950aa053ea794ea9c536a694ca9852ea594aa94526a4948a9051ea3946a8c516a2944a8850ea1942a84506a0940a804fe9f93ea7c4f69e93ca78 ++
      wordBlock 11 60 0x7caf91f1be27c2f6debbd67aaf51e9bd263ec798eb1c636c698cb1862ec598ab14626c4988b1061ec3986b0c616c2984b0860ec1982b04606c0980b005febf97eafc5f6be97caf85eebd97aaf45e6bc978af0 ++
      wordBlock 11 60 0x8530a213c2684b09211c228430820fc1e83b0720dc1a8330620bc1682b05209c1282304207c0e81b03205c0a81302203c0680b01201c02803001ffbfe7faff1fdbfa7f2fc1f7bee7dafb1f5bea7d2fa1f3be6 ++
      wordBlock 11 60 0x2003c0300500525249c9292324247c8e91b23245c8a91322243c8690b21241c829032023fc7e8fb1f23dc7a8f31e23bc768eb1d239c728e31c237c6e8db1b235c6a8d31a233c668cb19231c628c30b215c2a ++
      wordBlock 11 60 0xfc1f43d07c0f61e44b89613e2784e89c1362684c8981122444808e11e2304688b1142003f8770f01cc378760ea1d0390710e01ac350660ca190318600be1782e86e0da1b0348680ce1883085c0b61682c811 ++
      wordBlock 11 60 0x2784ec9e9512a0548a614b292520a5143288504a01422704e89c93626a4dc989302684cc9912f2524a09312724a4909512c2564b8969222464848f92023c4748e11b1242544a0931102084088610e21442083 ++
      wordBlock 11 60 0x4588ad1522844e89912a2043a86d0d2234448850fa1e4388650c217326650c899232063cc718630e654cb18c316628c498831a614c2183304604b51602c458cb09592b6568ac15429c534a794628a51c9f13f ++
      wordBlock 11 60 0x562ac155aaa55cab5562b4564abd54abb574af95eabc4bc9752da5c4c298d312604be94526a414808fd1f2344668c916a4348492d2524949091d232454888f51e23b4728e91ba3846c8d517a2e4628c114a24 ++
      wordBlock 11 60 0x774e95d239f742e81d13a373ce75ce399736e69cc3975b8b6d6cada5a0b3d6a2d35a4b45672cd5c8b8d712e05c2b7d6f2dd5acb556c2d7582b0d62ac4584b3165ac8594b2563ac6580afd5b2b5572ae15bab3 ++
      wordBlock 11 60 0x7ccf95f13e17d8fadf3be87c6f91f03d87b4f65e93d47a6f3de73d17a0f35e63c2782f01dfbc5788f0ddf3b9760eadd53b7770ed9dabb3762ed1d93af75ceb5d63a9750e9dd33cb794f25e43c778cef5de3bb ++
      wordBlock 11 60 0xa013fa3045f8bd1762e45b8b51662644b8ab15229c528a313e284568b115e2744d89512223c4689310a20c4088910e1fc3688b0de1f43b8750e61ec3c8710d61a4318610be174338650b5fc3f77ecfd5f53e9 ++
      wordBlock 11 60 0x17a2f05d8ba01a0380600a01600692523a4d49687d0ea614be9552ea5b4b295d29a5149e91521a2f4668c516a2b45289513a4147e8f51da3946e8d511a2143686509a1742a84507a0d41681d02a093f67fd01 ++
      wordBlock 11 60 0x1f83f47d8fa1f23a0738e61ca390718f81ee3d47b0f41e63c4790f01de368708e01c437c6f0dd1b836c770ed1b2360698d71ac3546a0d21a2340630c519e338668cc18830c610c1196328648c017e2f8640c7 ++
      wordBlock 11 60 0x2a0548a8944286500a114129a53ca713e27e4ec9e93c296530a414a2924e49c13a26a4dc9b1112204508991223443c8710c21a42c8511923045c8b1152104248390520c40c811042023a4760eb1d44007f0ff ++
      wordBlock 11 60 0x41081d031f33ee7d8fa9f43e27c0f79f23d27b8f41e73da7b0f59e63ca7a8f21e33c474cea1d73ac754f09e03a2748ef9de3ba770ec9db3b4760e81cf39c734e61692d059cb31652b4564ad9572ac514a3946 ++
      wordBlock 11 60 0x664cd99ab34658cc197b2864ecad9532965cc9996b25642c819232364499d34a664d09b135a6a4ca9912824f40a81101a0242c8550a2014268490821141e8390620d416828ff9fd3fc800fe1fb3f47e4fc209 ++
      wordBlock 11 60 0x6e0dbdc738d718e2db53696ccd95b23686ced7db1b626bcd81b0b5c6bad35a634b694d65ac35b6b4d5dab349690d49a8b556a8d4da834f69cd1da3345688d05a033f67ccf5a1b42672cf19db3a670cdd98b33 ++
      wordBlock 11 60 0x7e6fc9f8be67cafb1f5be37c8fa9f4be17c4fa1f3bdf7baf71ef3d37a4f51c4387714e25c3385728e4dc9391720e59cab8f6e6e11bfb7e6fadedbe37a6f0dddbcb76706e09c0b806eadd1b93716dcdb5b636b ++
      wordBlock 11 60 0x99733264cce9a133e66cb696b2e25bcc699131e62cb49673025fcc49792fa5dcbd98730a60cba9732ba58cb095f2ca51ca29432824fc9e95b2b24dc9d9352664c49792d27252ca49572aa54ca894f29a4abf4 ++
      wordBlock 11 45 0x4e19c137e6f4dd9b93e27bcf69f93ee7d4f99eb3d279cdb9b53ba77ced9d93a675ce89d53ca73ce69cb39278cf09c738a6ccd89a735e6b4d49ab34a68cca).toArray

theorem row3216_length : List.length BetaIrreducible8Expanded.m3216.bad = 1425 := by decide +kernel

theorem row3216_window0 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 0 100 = true := by decide +kernel

theorem row3216_window1 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 100 100 = true := by decide +kernel

theorem row3216_window2 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 200 87 = true := by decide +kernel

theorem row3216_window3 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 287 70 = true := by decide +kernel

theorem row3216_window4 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 357 59 = true := by decide +kernel

theorem row3216_window5 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 416 53 = true := by decide +kernel

theorem row3216_window6 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 469 48 = true := by decide +kernel

theorem row3216_window7 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 517 44 = true := by decide +kernel

theorem row3216_window8 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 561 41 = true := by decide +kernel

theorem row3216_window9 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 602 39 = true := by decide +kernel

theorem row3216_window10 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 641 36 = true := by decide +kernel

theorem row3216_window11 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 677 35 = true := by decide +kernel

theorem row3216_window12 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 712 33 = true := by decide +kernel

theorem row3216_window13 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 745 32 = true := by decide +kernel

theorem row3216_window14 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 777 30 = true := by decide +kernel

theorem row3216_window15 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 807 29 = true := by decide +kernel

theorem row3216_window16 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 836 28 = true := by decide +kernel

theorem row3216_window17 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 864 28 = true := by decide +kernel

theorem row3216_window18 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 892 27 = true := by decide +kernel

theorem row3216_window19 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 919 26 = true := by decide +kernel

theorem row3216_window20 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 945 25 = true := by decide +kernel

theorem row3216_window21 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 970 25 = true := by decide +kernel

theorem row3216_window22 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 995 24 = true := by decide +kernel

theorem row3216_window23 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1019 23 = true := by decide +kernel

theorem row3216_window24 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1042 23 = true := by decide +kernel

theorem row3216_window25 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1065 22 = true := by decide +kernel

theorem row3216_window26 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1087 22 = true := by decide +kernel

theorem row3216_window27 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1109 22 = true := by decide +kernel

theorem row3216_window28 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1131 21 = true := by decide +kernel

theorem row3216_window29 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1152 21 = true := by decide +kernel

theorem row3216_window30 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1173 20 = true := by decide +kernel

theorem row3216_window31 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1193 20 = true := by decide +kernel

theorem row3216_window32 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1213 20 = true := by decide +kernel

theorem row3216_window33 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1233 19 = true := by decide +kernel

theorem row3216_window34 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1252 19 = true := by decide +kernel

theorem row3216_window35 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1271 19 = true := by decide +kernel

theorem row3216_window36 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1290 19 = true := by decide +kernel

theorem row3216_window37 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1309 18 = true := by decide +kernel

theorem row3216_window38 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1327 18 = true := by decide +kernel

theorem row3216_window39 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1345 18 = true := by decide +kernel

theorem row3216_window40 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1363 18 = true := by decide +kernel

theorem row3216_window41 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1381 17 = true := by decide +kernel

theorem row3216_window42 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1398 17 = true := by decide +kernel

theorem row3216_window43 : Scalars.locatedWindow BetaIrreducible8Expanded.m3216.bad beta1betaModes.m3216.bad row3216_addresses 1415 10 = true := by decide +kernel

theorem row3216 : Scalars.Receipt GateBits.models[3]! 3216 beta1betaModes.m3216.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible8Modes.m3216) (expanded := BetaIrreducible8Expanded.m3216.bad)
    (ids := BetaPrefixes.p331) (addresses := row3216_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible8Book.complete3216
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3216_window0 row3216_window1) row3216_window2) row3216_window3) row3216_window4) row3216_window5) row3216_window6) row3216_window7) row3216_window8) row3216_window9) row3216_window10) row3216_window11) row3216_window12) row3216_window13) row3216_window14) row3216_window15) row3216_window16) row3216_window17) row3216_window18) row3216_window19) row3216_window20) row3216_window21) row3216_window22) row3216_window23) row3216_window24) row3216_window25) row3216_window26) row3216_window27) row3216_window28) row3216_window29) row3216_window30) row3216_window31) row3216_window32) row3216_window33) row3216_window34) row3216_window35) row3216_window36) row3216_window37) row3216_window38) row3216_window39) row3216_window40) row3216_window41) row3216_window42) row3216_window43); rw [row3216_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts58
