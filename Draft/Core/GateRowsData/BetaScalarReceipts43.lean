module

public import Draft.Core.GateRowsData.ScalarOrbit3x2574Join
public import Draft.Core.GateRowsData.BetaIrreducible13Book
public import Draft.Core.GateRowsData.BetaIrreducible13Expanded
public import Draft.Core.GateRowsData.BetaIrreducible21Book
public import Draft.Core.GateRowsData.BetaIrreducible21Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible32Book
public import Draft.Core.GateRowsData.BetaIrreducible32Expanded
public import Draft.Core.GateRowsData.BetaIrreducible4Book
public import Draft.Core.GateRowsData.BetaIrreducible4Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts43

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2574 : Scalars.Receipt GateBits.models[3]! 2574 beta1betaModes.m2574.bad :=
  ScalarOrbit3x2574.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible4Book.complete2574

def row2594_addresses : Array Nat := (wordBlock 8 60 0x91908f8e8d8c8b8a8988873d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x84837e7d7271706f6a6915161718141f1e1d1c1b1a1913010005040302c8c7c6c5c4c3c2c1c0bfbebda4a3a2a1a09f9e9d9c9b9a9998979695949392 ++
      wordBlock 8 60 0xf4f3f2f1f0efeeedf6f5b8b7b5b6aeada8a7bcbbb9bab4b3b2b1afb0a9aaabaca6a588878c8b8a89807f8182767577787b7c7a7973746e6d6c6b8685 ++
      wordBlock 8 60 0xd8cac98a8988878c8b5354555667686364616266655f6052514f505c5b5e5d4d4e5a5957584b4c4849474a464544434142403f3e030201000504f7f8 ++
      wordBlock 8 33 0xebece4e3e6e5e8e7e1e2eae9d6d5d4d3e0dfd2d1dedddcdbd0cfcecdcccbdad9d7).toArray

theorem row2594_length : List.length BetaIrreducible32Expanded.m2594.bad = 273 := by decide +kernel

theorem row2594_window0 : Scalars.locatedWindow BetaIrreducible32Expanded.m2594.bad beta1betaModes.m2594.bad row2594_addresses 0 100 = true := by decide +kernel

theorem row2594_window1 : Scalars.locatedWindow BetaIrreducible32Expanded.m2594.bad beta1betaModes.m2594.bad row2594_addresses 100 100 = true := by decide +kernel

theorem row2594_window2 : Scalars.locatedWindow BetaIrreducible32Expanded.m2594.bad beta1betaModes.m2594.bad row2594_addresses 200 73 = true := by decide +kernel

theorem row2594 : Scalars.Receipt GateBits.models[3]! 2594 beta1betaModes.m2594.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible32Modes.m2594) (expanded := BetaIrreducible32Expanded.m2594.bad)
    (ids := BetaPrefixes.p33) (addresses := row2594_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible32Book.complete2594
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2594_window0 row2594_window1) row2594_window2); rw [row2594_length]; exact h))

def row2596_addresses : Array Nat := (wordBlock 9 60 0x52a9146a250a813e70379b8da6c359a8d26833998ca6431988a250279389a4c259289248239188a44219087e200f8783a1c0d86832180b8582a0e06830160a048080200 ++
      wordBlock 9 60 0x1c8e06e34198d86a10078482214098200e0686c32170a7fbf9fafc7dbe9f2f87bbd9cae471b89c2e06fb79badc6db69b2d86bb59aad469b495eae56ab156aa54aa14ea6 ++
      wordBlock 9 60 0x69b49b6da6eb7170b75b2d574b95e2ed68c05faf97ab1582cd649d4e26d34984ca552893492792c9748a40c2602f978aa5429948b85d2d968b2582b15c823e1e8f0763a ++
      wordBlock 9 60 0x3b1d4e471401fcfc7d3e1ec802a148a04e32188c05e2e168b056261288842241181408038fc7a3b1c83c1a070280c02130882c11eaf479bc9deee78bc1aed66cb61aad4 ++
      wordBlock 9 60 0x87c39d2e873b99daec75ba9a6d26ab51b6da6eb71b2d86bb599acc65b298ec664b218ad16833d9cc260b11868843a391e8c46a150c834222d148940a08f4793c1dce873 ++
      wordBlock 9 12 0x8dc6a331888c422f168ac522712).toArray

theorem row2596_length : List.length BetaIrreducible24Expanded.m2596.bad = 312 := by decide +kernel

theorem row2596_window0 : Scalars.locatedWindow BetaIrreducible24Expanded.m2596.bad beta1betaModes.m2596.bad row2596_addresses 0 100 = true := by decide +kernel

theorem row2596_window1 : Scalars.locatedWindow BetaIrreducible24Expanded.m2596.bad beta1betaModes.m2596.bad row2596_addresses 100 100 = true := by decide +kernel

theorem row2596_window2 : Scalars.locatedWindow BetaIrreducible24Expanded.m2596.bad beta1betaModes.m2596.bad row2596_addresses 200 87 = true := by decide +kernel

theorem row2596_window3 : Scalars.locatedWindow BetaIrreducible24Expanded.m2596.bad beta1betaModes.m2596.bad row2596_addresses 287 25 = true := by decide +kernel

theorem row2596 : Scalars.Receipt GateBits.models[3]! 2596 beta1betaModes.m2596.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m2596) (expanded := BetaIrreducible24Expanded.m2596.bad)
    (ids := BetaPrefixes.p331) (addresses := row2596_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible24Book.complete2596
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2596_window0 row2596_window1) row2596_window2) row2596_window3); rw [row2596_length]; exact h))

theorem row2598 : Scalars.Receipt GateBits.models[3]! 2598 beta1betaModes.m2598.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible13Modes.m2598) (expanded := BetaIrreducible13Expanded.m2598.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x9e68e271d4d245034c3ce5545d624b287001144083aeaa689647de6585d65544d24503ce34c2ca2461440c2040 ++
      wordBlock 6 36 0xc31bafb6c8606da34c3ce5d65544504d22892c80c2001105d35cb3).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible13Book.complete2598
    (by decide +kernel) (by decide +kernel)

def row2602_addresses : Array Nat := (wordBlock 10 60 0x1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a45815c561545414c52144461144410c400fc260942408c22084200541404c120441003c0e0340c01c060140400c0200400 ++
      wordBlock 10 60 0x3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce3349a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e ++
      wordBlock 10 60 0x745d073dce735cc72dca725c871dc6715c470dc2705c06fdbe6f5bc6edba6e5ac6adaa6a5a869d8a6258861d866158460d82605805fd7a5e5785dd765d5745cd725c4f23c4f03bcee3b4ec ++
      wordBlock 10 60 0x100200e308be2e8b62c8ae2a8a62889e268962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881e06815de775dc76dda765d875dd6755d474dd2 ++
      wordBlock 10 60 0x2dcb8300bd2f0c12fcbe2e4ba298a12749e27ca02a0a7288a3290a526c9c17c601745e168591705b13c501344e104420e03d0f83b0f0390e81605c1e07c1c074180641b0680a02c0000405 ++
      wordBlock 10 60 0x5a969599655a16758d625795f591615816f5c15c5755a56d585655755953555545494f52d4c541515354e318c72d8b52d0b32c8b12b8b02bcad2acac2a8a9320c9330ca32cc4314c230cbb ++
      wordBlock 10 60 0x7e1f77f9fd801ff7f1fb7e9f97d5f47d9f37c9f17a9e979de8791e3799e5789e1781df6c9b16c1af6b9ad6819f691a3699a5689a16799d6719b5f97d5f17b5d1735c9715d9755b56b5b96c ++
      wordBlock 10 60 0xc020000101005abaadab2aba9aa5aa6a8aaaa7a92a3a86a2a829fa729ba6a99a7a9da6297a4a91a5a95a5293a428fa3a8da2a89a328ba2287a1283a1a857c1ef7b9ed7b1eb8120380a01 ++
      wordBlock 10 60 0x4350c42d0742105411034190240509428fd400fc3ecf93e8fe3fcf53d8f83dcf43cc671a066194621846418c4b1304a1244811c370d4360cc340c8310a8290a0270c02f0ac2c0b42e02009 ++
      wordBlock 10 60 0x5214a51d41509465154450d3c4f53a4ed404f93f4e1394d9374d1354b52c4b92f4c9314cd304ad274a1264952a4a515451244892346d1c4852047d1d4791144d12441194611a459174390f ++
      wordBlock 10 60 0x93e4e9364490e4c9264b92a4891e4691642902418fe3e8f63a8f2398ee368d6388de348ce328c5b86ddb66d5b46cd926459a6659865d966559464d9063d8e6358c62d725c5765d5745cd49 ++
      wordBlock 10 51 0x2789de82a067c9ee809fa7f9f67a9e6749da759ce709be6e9b6729c66c9ae6a9a66899e669965e9766097e6498e5c96e629865895e5a96656956529465494e50).toArray

theorem row2602_length : List.length BetaIrreducible21Expanded.m2602.bad = 711 := by decide +kernel

theorem row2602_window0 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 0 100 = true := by decide +kernel

theorem row2602_window1 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 100 100 = true := by decide +kernel

theorem row2602_window2 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 200 87 = true := by decide +kernel

theorem row2602_window3 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 287 70 = true := by decide +kernel

theorem row2602_window4 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 357 59 = true := by decide +kernel

theorem row2602_window5 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 416 53 = true := by decide +kernel

theorem row2602_window6 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 469 48 = true := by decide +kernel

theorem row2602_window7 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 517 44 = true := by decide +kernel

theorem row2602_window8 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 561 41 = true := by decide +kernel

theorem row2602_window9 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 602 39 = true := by decide +kernel

theorem row2602_window10 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 641 36 = true := by decide +kernel

theorem row2602_window11 : Scalars.locatedWindow BetaIrreducible21Expanded.m2602.bad beta1betaModes.m2602.bad row2602_addresses 677 34 = true := by decide +kernel

theorem row2602 : Scalars.Receipt GateBits.models[3]! 2602 beta1betaModes.m2602.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible21Modes.m2602) (expanded := BetaIrreducible21Expanded.m2602.bad)
    (ids := BetaPrefixes.p331) (addresses := row2602_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible21Book.complete2602
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2602_window0 row2602_window1) row2602_window2) row2602_window3) row2602_window4) row2602_window5) row2602_window6) row2602_window7) row2602_window8) row2602_window9) row2602_window10) row2602_window11); rw [row2602_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts43
