module

public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts10

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1089_addresses : Array Nat := (wordBlock 9 60 0x239188a442190882401f8f87a3c1d8e8722c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x72b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64acd64b1582bd5cad52a9146a250a813e9e4ea70aa5429948a250279389a4c259289248 ++
      wordBlock 9 60 0x70301a07030100b86c2e12fb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb1f8f476391b8d46631178b456291389446210f873b1d6ea74ba1cee6 ++
      wordBlock 9 60 0x47235349b4b25d2a944622d148442a0d0481402211287431fc6e361a8d06238198c8602e168bc301a0c8803e1e0e06c3a1309044200a0582410030100400160b854280f ++
      wordBlock 9 60 0x8441e0d0582432170d85426070280c01fefe7ebf1f6f479bc9e2fa7cbe1eef67abc1deee76b2596ca633218ec362b1184ac55a9954a95429d389e4ea65309049a49228f ++
      wordBlock 9 60 0x20142413088400602000041e0e068332192c8e0f0580c0dfefd76baddee972b7db2d773b8dc2dd6db4da2d565b3d9ac762b0d7ec960af56eb95aacd76b157aad5aa754 ++
      wordBlock 9 60 0x3b9f8ec753a1cce270391f0fa7b3d1e0f26f351a4dc6d359b0d06733194c66431184c05f2f16cb45d2e15cb2582b074381b0c068321f0f080140b048202e160a8500e06 ++
      wordBlock 9 60 0xa1d1a8f45a250685389bcda6b349f5027f3d9e4ce6531984be5d3b9d4e65b2c93c9a572a94ca24b2491c8a43206532596bf60b0178be5eaed74b95aae168b75b275389e ++
      wordBlock 9 39 0x6371f8ec662f1589c461eeb77bb5d2df73b75b6e56cb5dc6e168b55a6cd65b3d4aa350a6d3e9d4ca552e9348).toArray

theorem row1089_length : List.length BetaIrreducible3Expanded.m1089.bad = 519 := by decide +kernel

theorem row1089_window0 : Scalars.locatedWindow BetaIrreducible3Expanded.m1089.bad beta1betaModes.m1089.bad row1089_addresses 0 100 = true := by decide +kernel

theorem row1089_window1 : Scalars.locatedWindow BetaIrreducible3Expanded.m1089.bad beta1betaModes.m1089.bad row1089_addresses 100 100 = true := by decide +kernel

theorem row1089_window2 : Scalars.locatedWindow BetaIrreducible3Expanded.m1089.bad beta1betaModes.m1089.bad row1089_addresses 200 87 = true := by decide +kernel

theorem row1089_window3 : Scalars.locatedWindow BetaIrreducible3Expanded.m1089.bad beta1betaModes.m1089.bad row1089_addresses 287 70 = true := by decide +kernel

theorem row1089_window4 : Scalars.locatedWindow BetaIrreducible3Expanded.m1089.bad beta1betaModes.m1089.bad row1089_addresses 357 59 = true := by decide +kernel

theorem row1089_window5 : Scalars.locatedWindow BetaIrreducible3Expanded.m1089.bad beta1betaModes.m1089.bad row1089_addresses 416 53 = true := by decide +kernel

theorem row1089_window6 : Scalars.locatedWindow BetaIrreducible3Expanded.m1089.bad beta1betaModes.m1089.bad row1089_addresses 469 48 = true := by decide +kernel

theorem row1089_window7 : Scalars.locatedWindow BetaIrreducible3Expanded.m1089.bad beta1betaModes.m1089.bad row1089_addresses 517 2 = true := by decide +kernel

theorem row1089 : Scalars.Receipt GateBits.models[3]! 1089 beta1betaModes.m1089.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible3Modes.m1089) (expanded := BetaIrreducible3Expanded.m1089.bad)
    (ids := BetaPrefixes.p33) (addresses := row1089_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible3Book.complete1089
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1089_window0 row1089_window1) row1089_window2) row1089_window3) row1089_window4) row1089_window5) row1089_window6) row1089_window7); rw [row1089_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts10
