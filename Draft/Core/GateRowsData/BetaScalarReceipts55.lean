module

public import Draft.Core.GateRowsData.ScalarOrbit3x3106Join
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaIrreducible1Book
public import Draft.Core.GateRowsData.BetaIrreducible1Expanded
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaIrreducible5Book
public import Draft.Core.GateRowsData.BetaIrreducible5Expanded
public import Draft.Core.GateRowsData.BetaIrreducible7Book
public import Draft.Core.GateRowsData.BetaIrreducible7Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts55

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3096_addresses : Array Nat := (wordBlock 9 60 0x2894072381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x6db69b2d86bb59aad469ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a28b65a2c960ae562a950a652 ++
      wordBlock 9 60 0xcce431f8ec6e33178ac4e230f86c2e130782c0e02a752a8d429f4ea6d32974aa4cca633097cba5b2c95caa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bb79badc ++
      wordBlock 9 60 0x1d8683a1b0e064301008848260e078200c070488c4220110783e170a0542c0c0682c1401000100a0201ec35faed6eb357aad4ea34fa6d2e9347a2d0e833f9ecee73379a ++
      wordBlock 9 60 0x66b2992c15eaf97ebb5e2e56eb85d3496ab45b2cd1a8e47a29188b48a49208240a010c84442250e85419fcfc4d2511c8c3e2612c9248221088045219047e3d2713c743c ++
      wordBlock 9 60 0xbf5f6ed77bade27141a051e8b43a451a89429f4f67f3c9dcea73369bcd267358c45e371c8cc6a2b148944e211688c3e190b87435a2c067b3998cb63b1586c86331184d0 ++
      wordBlock 9 60 0x40240e060a05c2a160100c000102813c7e1eff93c5e0ef79bcbe7eef73d1dbed767b1d7eb757a9d1e9f4b2b98cbe5b2393ca64b0b84c1e0b0380c461f0d7abddf2f37f ++
      wordBlock 9 60 0x492391a8f3e1f4e87b3b9e4f4763c1d4e67238994e06f321b8da63311a4d8683599cd46630980be5e2e9702610090441c0f1108042230f8781a0a05830341b0e0743019 ++
      wordBlock 9 60 0xadd72ad55aa46635178c4723701814160d008240dff0a83c2610f77c3c5e0f67abb1deeb773a9dae97a3a1e6f273bf9f8fd7dbe9cce372395f2e270b7dc08b462292091 ++
      wordBlock 9 60 0xe070b83d0dfef37bbee6f3b9fccdceef75b8db6df6bb1d9ed36582c0e031187c36170983b7dc2e36eba5cee56db65aed569b3d9ac565b0d92c163afd7abb68ad55eb159 ++
      wordBlock 9 9 0x1c6e4f1791c4e3f0f97ca).toArray

theorem row3096_length : List.length BetaIrreducible5Expanded.m3096.bad = 609 := by decide +kernel

theorem row3096_window0 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 0 100 = true := by decide +kernel

theorem row3096_window1 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 100 100 = true := by decide +kernel

theorem row3096_window2 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 200 87 = true := by decide +kernel

theorem row3096_window3 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 287 70 = true := by decide +kernel

theorem row3096_window4 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 357 59 = true := by decide +kernel

theorem row3096_window5 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 416 53 = true := by decide +kernel

theorem row3096_window6 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 469 48 = true := by decide +kernel

theorem row3096_window7 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 517 44 = true := by decide +kernel

theorem row3096_window8 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 561 41 = true := by decide +kernel

theorem row3096_window9 : Scalars.locatedWindow BetaIrreducible5Expanded.m3096.bad beta1betaModes.m3096.bad row3096_addresses 602 7 = true := by decide +kernel

theorem row3096 : Scalars.Receipt GateBits.models[3]! 3096 beta1betaModes.m3096.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible5Modes.m3096) (expanded := BetaIrreducible5Expanded.m3096.bad)
    (ids := BetaPrefixes.p33) (addresses := row3096_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible5Book.complete3096
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3096_window0 row3096_window1) row3096_window2) row3096_window3) row3096_window4) row3096_window5) row3096_window6) row3096_window7) row3096_window8) row3096_window9); rw [row3096_length]; exact h))

theorem row3106 : Scalars.Receipt GateBits.models[3]! 3106 beta1betaModes.m3106.bad :=
  ScalarOrbit3x3106.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible18Book.complete3106

def row3108_addresses : Array Nat := (wordBlock 9 60 0x4ca612e964aa51269047a391a8c45a2906824091c8c452210c8441200fc7c3d1e0ec74391c0dc6c200f8783a1c0d86832180b8582a14098482210078381a0c018080200 ++
      wordBlock 9 60 0xa8d42994aa4d228f259248e45219047e3d1d8e43a1b0c85c2a130883c1a0b0481c098ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057a813e9e4ea71369a ++
      wordBlock 9 60 0x3f9f4f87a3d9e0ee793b1d50074389c0e46f398c86631178b86a34180ac5a2c1509c4c241088c4429140940a040381acb64b1d8ac360afd7abb5cadd6ab358abd5aab54 ++
      wordBlock 9 60 0x87c6e2d1a8cc622f118ac5227127ebddeaf680bfe00fe7e3e9f6f97c3c9e8f378bbddaeb763c1dcae56a994aac55aa554a853a8d48a250a491c8c4523d1a8b4421d127e ++
      wordBlock 9 60 0x2e168ae562c954b0532a148a24a249409a4f271309648058281208c2617178ac4e230f86c1e0b0380bf5f6ff7cbddeaa752a7d2e8f49a45168d43a1506813fa24fa7b10 ++
      wordBlock 9 60 0x7539dbce57338dc8dc6eb6db4d56cb5db0d66a33598cb6534da4cf68b419cc764b218c914623d168e452350886429b8da6c359a8d2683319cca6431988c05e2f974c25b ++
      wordBlock 9 54 0x2dd6dbc5daeb77ba5e6d76ab65a6e772b8dc2df68b359e9d4da451e933b9e4e26f399b4d6753499cca632f984b6592e95caa512794c99c4e16fb81d0e9).toArray

theorem row3108_length : List.length BetaIrreducible7Expanded.m3108.bad = 414 := by decide +kernel

theorem row3108_window0 : Scalars.locatedWindow BetaIrreducible7Expanded.m3108.bad beta1betaModes.m3108.bad row3108_addresses 0 100 = true := by decide +kernel

theorem row3108_window1 : Scalars.locatedWindow BetaIrreducible7Expanded.m3108.bad beta1betaModes.m3108.bad row3108_addresses 100 100 = true := by decide +kernel

theorem row3108_window2 : Scalars.locatedWindow BetaIrreducible7Expanded.m3108.bad beta1betaModes.m3108.bad row3108_addresses 200 87 = true := by decide +kernel

theorem row3108_window3 : Scalars.locatedWindow BetaIrreducible7Expanded.m3108.bad beta1betaModes.m3108.bad row3108_addresses 287 70 = true := by decide +kernel

theorem row3108_window4 : Scalars.locatedWindow BetaIrreducible7Expanded.m3108.bad beta1betaModes.m3108.bad row3108_addresses 357 57 = true := by decide +kernel

theorem row3108 : Scalars.Receipt GateBits.models[3]! 3108 beta1betaModes.m3108.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible7Modes.m3108) (expanded := BetaIrreducible7Expanded.m3108.bad)
    (ids := BetaPrefixes.p331) (addresses := row3108_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible7Book.complete3108
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3108_window0 row3108_window1) row3108_window2) row3108_window3) row3108_window4); rw [row3108_length]; exact h))

def row3114_addresses : Array Nat := (wordBlock 11 60 0x921202384608a110218420821001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600600b0140240280400600800800 ++
      wordBlock 11 60 0x15a2b0558aa1522a0538a614a290518a21422804f89e13a1f03d87a0f21e03b8760ea1d0398720e21c03786e0da1b03586a0d21a0338660ca190318620c21802f85e0ba1582a8520a21402784e09a1302584a ++
      wordBlock 11 60 0x32e658ca994326648c2984306608c097e2fa3706d8da1b23606b8d61aa350698d21a2340678ce19a330658ca192320638c618a310618c21823005f8be17a2f05d8ba1722e05b8b616a2d0598b21622c0578ae ++
      wordBlock 11 60 0x41c8350620b414825041cc396728e49c838e718e29c4386708e09c037e6f8de9bc3766e8dc9b836e6d8da9b43666c8d89b035e6b8d69ac3566a8d49a834e698d29a4346688d09a033e678ce99c336668cc998 ++
      wordBlock 11 60 0x602c017fafe5fa915222434849052023f47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a51422744c895122234448851021f43c8750e21b4348650c21742c8550a2134248450820f ++
      wordBlock 11 60 0x6eadd1b9b726e2dc1b7b6e6dad31a5b4a692d21a3b4668ad11a1b42682d019fb3e67acf19db3a672ce19bb3666acd199b32662cc197b2e65ac6d8d319630c5d87b0e61ac3185b0a612c2183b0660ac1181b02 ++
      wordBlock 11 60 0x80f01a02c0480700a00c007feff9febfc7f6fe9fcbf87eefd9fabf47e6fc9f8bf07defb9f6be97cef89f0be07bef79eebdc7b6f69ecbd87aef59eabd47a6f49c1b82702e01bfb7e6fadf1bdb7a6f2de1bbb76 ++
      wordBlock 11 60 0x4e0781001f0300680c81602e0540a00800c01c0000200315e2b4558a914e294518a113e2744d89912e2544989111e2344588910e214418810fe1f43d8790ee1d4398710de08c1081f03a06c0c81702a04c08 ++
      wordBlock 11 60 0xfe1f43f08610820c2e05b0a814c2484c096128208400861081c8360740e01b84d0a013c2704808a110238460760fc1f03d0780cc1a8340540a41682c056084128240460880d81d0380bc170320620c013028 ++
      wordBlock 11 60 0x2d25a0b21592aa550ad95a2b055cab1532a4544a814e29a530a594f294504a2143284524a414728c5149f93e2804f44c09912e2504989612a2444e09b1342484608b12023c4708d1142244408710a20840880 ++
      wordBlock 11 60 0x3c0770ee9e53c8798f11de3b476cec1d73ac754e89d03b2750e99d239c73ce6991320638c798d3005fcb91732e85c4b816f2dc5acb616a2da59cb31652c6588af15d2c2580af95c2f65f0bb1752f05dcbc97a ++
      wordBlock 11 60 0x5a4b45682d65aab516bacf59ab3165ac658ab1160ac059cb2963ac9590b0961abf3fc7f0fe9fb3f47e0fba0640e7fd01201400815022033f27ccfa1ef3d47a4fa9f63e27c0f91eb3dc7b4f61e73d078cef9e1 ++
      wordBlock 11 60 0x656ca99431662ac418a313622c4982303604c05802ff5fcbf58430760cc157daf85f2be97a2f35e4bc576aee5d6bc177aec5c2bf17baf65eaba5752e85c6b9d732e55c8b89702df5b6b696cade5bab716c2d3 ++
      wordBlock 11 60 0x7baf61e9bd07a2f3de73cc79af2de53c9790f0de13c1780f15e23c778cef9de3bf77aeedb2b6c6d4dadb33696ceda1b1b626c8d85af3606bed75ae35a6b6d65ac3576a4d45a834f6a8d4dab35569cd3596329 ++
      wordBlock 11 60 0x94128a51ca494327a4fc318610be16c2e8590ae1542984d09213c258510da1ac348650ce10c2084708a0ec1c83706a0cc1883d07e0bc1682b05209c127d8fa1f1be47b6f65ee3da7aef59ea3d57a4f79f03df ++
      wordBlock 11 60 0x4a0901802f05c0c81881f03c0801602b0540a41681c036074138260500640c01a0260480881001e0340700100000a5f4bc97b2ea5c4b99772ca58cb095f2de5b4b59692ce554a995129e534a595b2b2574ab ++
      wordBlock 11 60 0x1e43c47a0ed1d83c0778ee1d63a0738ea1d2388728e61c8384700df1c63786e8590b415c2c0420821002184f09c1342803f0780ec1f03d0941242604b0720e01b8360741182404508811c1a03306a08c11021 ++
      wordBlock 11 60 0x2744909292124047c9192223c4e49c1332644d49a13726c4748e1312364548a11a23245c8b11822643c8710d2204488890c2164288490820e418828ff2024007f1042064087e8fc1f63e87c8f81ee3d8798f5 ++
      wordBlock 11 60 0x4de99932a6e4da99131a624d89ad352694c09852c25f4bc9752ba564b896d2d2554b295129a4d49892d252524a294124a4749093927a4631862cc498a31061cc312e25e4c0949282564a89612d24e4989e13b ++
      wordBlock 11 60 0x562ab956aac560abd55a9e53aa85502a2536a694e29f524a4549a9952ea594c295528a294428951ea414728750ca3542a82508a0d45a8c5029d53a2764e49cd402714fe9f93ba7a4f29e13ea7c4f69c134267 ++
      wordBlock 11 60 0x728e45c838f714e31c6b8e716e1dc3389710e15c232764cc9591b24644c858e31e640c758fb005febf97eb0860ec1982b04606c0980aaa552a9d542bc57aaf95daba572ad55bab856ca995a2a5546a9159ab2 ++
      wordBlock 11 60 0x8b8fadf53e67caf59eabd77a8f79f03dd7bef4dee3db7b2f69e93d8774ed5dcbb876eed9da3b3764ec5d53a9758eadd83af75ceb5d3ba6750e95d2395746e89d0ba073ee79ceb9c736e69ccb96730e5dc9b92 ++
      wordBlock 11 60 0x9272524949191f23a4848890f22642c8490d23645c8c9151fe41c829032023ec7e8f91e63dc788f51da3ac748e71c6384728df1ba3bc6d8d91aa35c678cd1a6344608bf17a31c628c31963245b8b51662c45d ++
      wordBlock 11 9 0x49d9372724cc9793126a4b495).toArray

theorem row3114_length : List.length BetaIrreducible3Expanded.m3114.bad = 1389 := by decide +kernel

theorem row3114_window0 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 0 100 = true := by decide +kernel

theorem row3114_window1 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 100 100 = true := by decide +kernel

theorem row3114_window2 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 200 87 = true := by decide +kernel

theorem row3114_window3 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 287 70 = true := by decide +kernel

theorem row3114_window4 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 357 59 = true := by decide +kernel

theorem row3114_window5 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 416 53 = true := by decide +kernel

theorem row3114_window6 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 469 48 = true := by decide +kernel

theorem row3114_window7 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 517 44 = true := by decide +kernel

theorem row3114_window8 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 561 41 = true := by decide +kernel

theorem row3114_window9 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 602 39 = true := by decide +kernel

theorem row3114_window10 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 641 36 = true := by decide +kernel

theorem row3114_window11 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 677 35 = true := by decide +kernel

theorem row3114_window12 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 712 33 = true := by decide +kernel

theorem row3114_window13 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 745 32 = true := by decide +kernel

theorem row3114_window14 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 777 30 = true := by decide +kernel

theorem row3114_window15 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 807 29 = true := by decide +kernel

theorem row3114_window16 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 836 28 = true := by decide +kernel

theorem row3114_window17 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 864 28 = true := by decide +kernel

theorem row3114_window18 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 892 27 = true := by decide +kernel

theorem row3114_window19 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 919 26 = true := by decide +kernel

theorem row3114_window20 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 945 25 = true := by decide +kernel

theorem row3114_window21 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 970 25 = true := by decide +kernel

theorem row3114_window22 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 995 24 = true := by decide +kernel

theorem row3114_window23 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1019 23 = true := by decide +kernel

theorem row3114_window24 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1042 23 = true := by decide +kernel

theorem row3114_window25 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1065 22 = true := by decide +kernel

theorem row3114_window26 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1087 22 = true := by decide +kernel

theorem row3114_window27 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1109 22 = true := by decide +kernel

theorem row3114_window28 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1131 21 = true := by decide +kernel

theorem row3114_window29 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1152 21 = true := by decide +kernel

theorem row3114_window30 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1173 20 = true := by decide +kernel

theorem row3114_window31 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1193 20 = true := by decide +kernel

theorem row3114_window32 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1213 20 = true := by decide +kernel

theorem row3114_window33 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1233 19 = true := by decide +kernel

theorem row3114_window34 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1252 19 = true := by decide +kernel

theorem row3114_window35 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1271 19 = true := by decide +kernel

theorem row3114_window36 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1290 19 = true := by decide +kernel

theorem row3114_window37 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1309 18 = true := by decide +kernel

theorem row3114_window38 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1327 18 = true := by decide +kernel

theorem row3114_window39 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1345 18 = true := by decide +kernel

theorem row3114_window40 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1363 18 = true := by decide +kernel

theorem row3114_window41 : Scalars.locatedWindow BetaIrreducible3Expanded.m3114.bad beta1betaModes.m3114.bad row3114_addresses 1381 8 = true := by decide +kernel

theorem row3114 : Scalars.Receipt GateBits.models[3]! 3114 beta1betaModes.m3114.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible3Modes.m3114) (expanded := BetaIrreducible3Expanded.m3114.bad)
    (ids := BetaPrefixes.p331) (addresses := row3114_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible3Book.complete3114
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3114_window0 row3114_window1) row3114_window2) row3114_window3) row3114_window4) row3114_window5) row3114_window6) row3114_window7) row3114_window8) row3114_window9) row3114_window10) row3114_window11) row3114_window12) row3114_window13) row3114_window14) row3114_window15) row3114_window16) row3114_window17) row3114_window18) row3114_window19) row3114_window20) row3114_window21) row3114_window22) row3114_window23) row3114_window24) row3114_window25) row3114_window26) row3114_window27) row3114_window28) row3114_window29) row3114_window30) row3114_window31) row3114_window32) row3114_window33) row3114_window34) row3114_window35) row3114_window36) row3114_window37) row3114_window38) row3114_window39) row3114_window40) row3114_window41); rw [row3114_length]; exact h))

def row3132_addresses : Array Nat := (wordBlock 8 60 0x7d7c7b7a6f6e6d6c6b6a696867666564636261605f5e5d5c5b5a31302f2e2d2c2b2a292827261514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x64605b5c5a656162635e5d5f575659585554525351504f4e1d1b1e1c1a25211f2224232018161917010005040302b6b4afae87868584838281807f7e ++
      wordBlock 8 60 0x474645444c4d4b4a4243403f413e3c3d3837393b3a3634333532030201000504b9b5b0b1a6a5a4adacaba8a7aaa9a2a0a3a177797876737275747071 ++
      wordBlock 8 42 0xb8b7b3b29f9e9a9c9d9b97969998949395928f8e8c8d8b8a9190898860655d5e5f645a5c5b6263614948).toArray

theorem row3132_length : List.length BetaIrreducible1Expanded.m3132.bad = 222 := by decide +kernel

theorem row3132_window0 : Scalars.locatedWindow BetaIrreducible1Expanded.m3132.bad beta1betaModes.m3132.bad row3132_addresses 0 100 = true := by decide +kernel

theorem row3132_window1 : Scalars.locatedWindow BetaIrreducible1Expanded.m3132.bad beta1betaModes.m3132.bad row3132_addresses 100 100 = true := by decide +kernel

theorem row3132_window2 : Scalars.locatedWindow BetaIrreducible1Expanded.m3132.bad beta1betaModes.m3132.bad row3132_addresses 200 22 = true := by decide +kernel

theorem row3132 : Scalars.Receipt GateBits.models[3]! 3132 beta1betaModes.m3132.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible1Modes.m3132) (expanded := BetaIrreducible1Expanded.m3132.bad)
    (ids := BetaPrefixes.p33) (addresses := row3132_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible1Book.complete3132
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3132_window0 row3132_window1) row3132_window2); rw [row3132_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts55
