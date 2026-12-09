module

public import Draft.Core.GateRowsData.ScalarOrbit3x1146Join
public import Draft.Core.GateRowsData.BetaIrreducible13Book
public import Draft.Core.GateRowsData.BetaIrreducible13Expanded
public import Draft.Core.GateRowsData.BetaIrreducible21Book
public import Draft.Core.GateRowsData.BetaIrreducible21Expanded
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts15

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1138_addresses : Array Nat := (wordBlock 10 60 0x2108315c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b41705815050130480801c060140400c0200400 ++
      wordBlock 10 60 0x4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d1444d124451042d0a425082809f2789d2709b26899260972589525093248912408f2388d2308b228892208721885 ++
      wordBlock 10 60 0x6599565193649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e15a5655855d565555454d525455053d4e5354c52d4a5254851d465154450d42505404fd3e ++
      wordBlock 10 60 0x96e5a9665895e569565494e529465093e4e9364c92e4a9264891e469164490e2a8a62889e268962488e228862087e1e8761c86e1a8661885e168561484e0a8260480e028059b6699966197 ++
      wordBlock 10 60 0xbfefebf6fcbeefabe6f8bdef6bd6f4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee6b96e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b56d4b4eceb366899e669966498e629866097e5e9765c ++
      wordBlock 10 60 0x1f07f1f8791ec7a1e0771d8751d0731bc6e1b06d18c62194640b02b0a8290a0270441003c0e0340c02c0a0274ed374cd2f4ad2748d1f46d1744d0f42d0740cff08c1f06c1704c0f02c0700 ++
      wordBlock 10 60 0x4811f4790f4390c4350741905411033f4fe3f0f83dcf63d4f43ccf23bcee3c4f03b4ec40901400ff3ecfa3e4ea3ac81208711c87019c661ac6a1a4681846017c5e1705d1685b164582007d ++
      wordBlock 10 60 0x7adec7b5dd779df5dd765d5715c16f58d645856257d605755e56d5c5d1735c96a5a56859d6e5b56c5ad665953c4f528499244a527495234d9344c9374d5334c52f4b52b4c12e4b12a48921 ++
      wordBlock 10 60 0x90a418e2378da358ea398ca319023f8fa3b8f23d8d2338ba2d8b22b8c22f84a118220781a057e5f87fdfd7ee007f9fc7e9e87a5e7799e5791e3789e1781f77d9f57d1f37c9f17c1ef7b9ea ++
      wordBlock 10 60 0xc6f1cc8b21c7f20c6317c5b15c2b09c3b0dc2f0cc4b11c3f10b42cfb2ac9b2eccafec0b0ac1b12c3af2bbaeab9ae2b7b22c7b1ac5afabdadab5ad2b3abaadab2abac2afacab1aa2a7aaaa9 ++
      wordBlock 10 60 0x842007c1d0781c06c1a06019e93a3e839fe87a2e7b9de739be6b99e6397e5796cb72ecf73bce73ecf33ace336cd332cdf35ccf31cc32fc6b19c5313cb32bcab28ca726c9723c9327c7b1d ++
      wordBlock 10 60 0x34cd5358dc374db368d033cce330cd32cca2c4b02bcc631cc9320c5310ae2b4ac2aca5298a829ca92a8c230cc1300bf2ecbe2f4bc2e8b92e0b72d8a428ca1288b52d0b32c8250982408c22 ++
      wordBlock 10 60 0x6819f6799d695a468da26859c4ed3a4b5304b12f4ad2e4a9264a5254a12449d234d1374cd364c9354c51c4751b4691946117459153a0e939ce6394d9360d737cde390e3388e0384d2344d4 ++
      wordBlock 10 60 0x83e0d8320b839d5751d9771d876dd7769d6749d3745d073dce735cc72dca721c9711c3709c1701bf6f9bd6e5ba6f1bb71dc6715b86ddb66a1a7699b46d5b26cdb16c1ae6bdad6b1aa6ada9 ++
      wordBlock 10 60 0xa8e94a4e90a3e92a46a2a86a0a7e9da7a9ca6e9aa668ea3698a5e96a5688a1e86a1682a0684a0e89a2a8ca2e809fe7a9e67c9ee7e9f6739ca789de769c66f9c2759d26c9ae6e9b66a9a610 ++
      wordBlock 10 60 0xe1b74dcf7adf779df378def77e0784e0383dff82dfb75ddb5ed775bd7365da76ada367d8f64d8b61d9b71dcb70dbf6ddbb6cdaf5ad6760d7f50d3f57d6356d5753d5352d46d2b46a6a96a4 ++
      wordBlock 10 15 0x394e4f90e3f8de3b92e478ce2f8ae2788e1f85).toArray

theorem row1138_length : List.length BetaIrreducible25Expanded.m1138.bad = 975 := by decide +kernel

theorem row1138_window0 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 0 100 = true := by decide +kernel

theorem row1138_window1 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 100 100 = true := by decide +kernel

theorem row1138_window2 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 200 87 = true := by decide +kernel

theorem row1138_window3 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 287 70 = true := by decide +kernel

theorem row1138_window4 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 357 59 = true := by decide +kernel

theorem row1138_window5 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 416 53 = true := by decide +kernel

theorem row1138_window6 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 469 48 = true := by decide +kernel

theorem row1138_window7 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 517 44 = true := by decide +kernel

theorem row1138_window8 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 561 41 = true := by decide +kernel

theorem row1138_window9 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 602 39 = true := by decide +kernel

theorem row1138_window10 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 641 36 = true := by decide +kernel

theorem row1138_window11 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 677 35 = true := by decide +kernel

theorem row1138_window12 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 712 33 = true := by decide +kernel

theorem row1138_window13 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 745 32 = true := by decide +kernel

theorem row1138_window14 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 777 30 = true := by decide +kernel

theorem row1138_window15 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 807 29 = true := by decide +kernel

theorem row1138_window16 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 836 28 = true := by decide +kernel

theorem row1138_window17 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 864 28 = true := by decide +kernel

theorem row1138_window18 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 892 27 = true := by decide +kernel

theorem row1138_window19 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 919 26 = true := by decide +kernel

theorem row1138_window20 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 945 25 = true := by decide +kernel

theorem row1138_window21 : Scalars.locatedWindow BetaIrreducible25Expanded.m1138.bad beta1betaModes.m1138.bad row1138_addresses 970 5 = true := by decide +kernel

theorem row1138 : Scalars.Receipt GateBits.models[3]! 1138 beta1betaModes.m1138.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible25Modes.m1138) (expanded := BetaIrreducible25Expanded.m1138.bad)
    (ids := BetaPrefixes.p331) (addresses := row1138_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible25Book.complete1138
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1138_window0 row1138_window1) row1138_window2) row1138_window3) row1138_window4) row1138_window5) row1138_window6) row1138_window7) row1138_window8) row1138_window9) row1138_window10) row1138_window11) row1138_window12) row1138_window13) row1138_window14) row1138_window15) row1138_window16) row1138_window17) row1138_window18) row1138_window19) row1138_window20) row1138_window21); rw [row1138_length]; exact h))

def row1140_addresses : Array Nat := (wordBlock 8 60 0x81807f7e7d7c7b7a79787776756665646362615e5d34333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b0f0e0d0c080706050403020100 ++
      wordBlock 8 60 0x8e8b8a8d8c8974737271706f605f5a595052514f4c4b5c5b5655585754534e4d4a491e1d1b1c1f201718191a0a0b0902030001050488878685848382 ++
      wordBlock 8 60 0x696e6d6c6b68673f40474648453d3e43443b3a393c3837414235361b1c201f1d1e1314161512111001000405020398979493908f9c9a9b9996959291 ++
      wordBlock 8 21 0xa8a7b0afa6a5adaeacaba4a3aaa9a0a2a19f9e9d6a).toArray

theorem row1140_length : List.length BetaIrreducible13Expanded.m1140.bad = 201 := by decide +kernel

theorem row1140_window0 : Scalars.locatedWindow BetaIrreducible13Expanded.m1140.bad beta1betaModes.m1140.bad row1140_addresses 0 100 = true := by decide +kernel

theorem row1140_window1 : Scalars.locatedWindow BetaIrreducible13Expanded.m1140.bad beta1betaModes.m1140.bad row1140_addresses 100 100 = true := by decide +kernel

theorem row1140_window2 : Scalars.locatedWindow BetaIrreducible13Expanded.m1140.bad beta1betaModes.m1140.bad row1140_addresses 200 1 = true := by decide +kernel

theorem row1140 : Scalars.Receipt GateBits.models[3]! 1140 beta1betaModes.m1140.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible13Modes.m1140) (expanded := BetaIrreducible13Expanded.m1140.bad)
    (ids := BetaPrefixes.p33) (addresses := row1140_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible13Book.complete1140
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1140_window0 row1140_window1) row1140_window2); rw [row1140_length]; exact h))

def row1144_addresses : Array Nat := (wordBlock 10 60 0x1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b4210801805c160541404c120240800c0200400 ++
      wordBlock 10 60 0x5555454d525455053d4e5354851d42504b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b16c5a ++
      wordBlock 10 60 0x78de2785e077dde775dc76dda765d875dd6755d474dd2745d073dce6edba6e5b86ddb66d5b46c5b069da6685a067d9e6759c66d9a665985cd725c5705bd6e5b56c5ad6a5a55a5655855d56 ++
      wordBlock 10 60 0xadeb6ad6b4aceb28e6388de368d6348ce328c6308be2e8b62c8ae2a8a62889e268962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e7b5ec7adea7a5e879de6795e4 ++
      wordBlock 10 60 0x1bc701b86d1a06218c5f1786a1a46b1b06619c65190611805c1742b0b01f0741e0701b06819044100140701804b8ee2b86e0b7edeb76dcb3eceb36ccb2ecab26c8b1ec6b16c4afebeae6b8 ++
      wordBlock 10 60 0x4e53b4e9364d1354b92d4bd2c4912549d294a1264ad2a485224691846514455234751e4711b47d204591721c8821083214861e8791f07b1f87d1d0731d8752248a204821fc801dc781c472 ++
      wordBlock 10 60 0x71dc6735cc725c86cdb26bdae695a468da266d9a665986759c65d96641916559464d926398f63565599675a16458d625855d5795c56d6057d495294450d3f4f93c4f5374c5304cd3250138 ++
      wordBlock 10 60 0xaaeaaaa6a8a769ca6698a5e96a5694a4693a4a90a368ca3e8ea1e86a2a89a2e888260882e0a8060380a007fdfe7f1fd7edfa8360c81e06816047e1f97d5f47cdf27c5f07ddf67bdee72dca ++
      wordBlock 10 60 0x8c220942409c260380f0300b0340abfefebf6fcbeefabe6f8b6edab66d8b5ed6b56d4b4ed2b46d0b06c0af6bcad2b5acab3adeb6ab6acabeaea9ea6a96a4a8ea2a869fa829ea6e9aac6b0 ++
      wordBlock 10 60 0x3b8f33a0ea3a4e73b0eb3c8f1370db35cd8364da398e5390e3384e2354d634cd4380df344d2340cf378dd334ce328c932ccc300c831cbe2fcc3310c5318bb2e8bc2f4c1308b82e42a0a428 ++
      wordBlock 10 60 0x6158662d8c611836097f5f9806057c5f5785ed745d5765dd7a5e54c52d455190e4350b431134290942107449054190440d0f4451040900404ff3f4fe3ecfa3f0f93e0f73bcf03d0f63d4ed ++
      wordBlock 10 60 0x97a5c93e4e9364c9665895a579565494e5292e4a946509264891e46916448fe3e8f63c90e42906408ee3a705c06fdbe715c470dc26f5bc6b5ac6adaa6a5a8665986759c66d9a6258a61d88 ++
      wordBlock 10 60 0xbb6ecba6e8b9ee6b96e4b0ec2aeebaaceb2adab7ad2b59d6749de76a1684a0e829f67ca02819fe7e9ce729ee7a9c6709be6e9e6789a6689b66c9ae6a9966498a639866099e6696e5a97e5d ++
      wordBlock 10 12 0xbdef6bd6f4bcef2bc6f0baeeabbeee).toArray

theorem row1144_length : List.length BetaIrreducible21Expanded.m1144.bad = 792 := by decide +kernel

theorem row1144_window0 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 0 100 = true := by decide +kernel

theorem row1144_window1 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 100 100 = true := by decide +kernel

theorem row1144_window2 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 200 87 = true := by decide +kernel

theorem row1144_window3 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 287 70 = true := by decide +kernel

theorem row1144_window4 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 357 59 = true := by decide +kernel

theorem row1144_window5 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 416 53 = true := by decide +kernel

theorem row1144_window6 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 469 48 = true := by decide +kernel

theorem row1144_window7 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 517 44 = true := by decide +kernel

theorem row1144_window8 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 561 41 = true := by decide +kernel

theorem row1144_window9 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 602 39 = true := by decide +kernel

theorem row1144_window10 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 641 36 = true := by decide +kernel

theorem row1144_window11 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 677 35 = true := by decide +kernel

theorem row1144_window12 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 712 33 = true := by decide +kernel

theorem row1144_window13 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 745 32 = true := by decide +kernel

theorem row1144_window14 : Scalars.locatedWindow BetaIrreducible21Expanded.m1144.bad beta1betaModes.m1144.bad row1144_addresses 777 15 = true := by decide +kernel

theorem row1144 : Scalars.Receipt GateBits.models[3]! 1144 beta1betaModes.m1144.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible21Modes.m1144) (expanded := BetaIrreducible21Expanded.m1144.bad)
    (ids := BetaPrefixes.p331) (addresses := row1144_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible21Book.complete1144
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1144_window0 row1144_window1) row1144_window2) row1144_window3) row1144_window4) row1144_window5) row1144_window6) row1144_window7) row1144_window8) row1144_window9) row1144_window10) row1144_window11) row1144_window12) row1144_window13) row1144_window14); rw [row1144_length]; exact h))

theorem row1146 : Scalars.Receipt GateBits.models[3]! 1146 beta1betaModes.m1146.bad :=
  ScalarOrbit3x1146.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible9Book.complete1146

end Seven.GateSheet.BetaScalarReceipts15
