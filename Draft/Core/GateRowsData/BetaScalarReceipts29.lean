module

public import Draft.Core.GateRowsData.ScalarOrbit3x1810Join
public import Draft.Core.GateRowsData.ScalarOrbit3x1818Join
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaIrreducible7Book
public import Draft.Core.GateRowsData.BetaIrreducible7Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts29

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1810 : Scalars.Receipt GateBits.models[3]! 1810 beta1betaModes.m1810.bad :=
  ScalarOrbit3x1810.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible18Book.complete1810

def row1812_addresses : Array Nat := (wordBlock 10 60 0x1986519063188611805f1785d1705b168591605715855150530cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541103c0801c0400c0200400 ++
      wordBlock 10 60 0x5154450d42505404fd3e4e5384c5304bd054110340901400ff3f8fd3f0fb3e8e839ce6394e438ce2384e037cde374dc36cda364d8344d033cce334cc32cca324c530c6d1b06b1a8691a067 ++
      wordBlock 10 60 0x806007fdfe7d9f57c5f07bd9c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d865856057d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a5254851d46 ++
      wordBlock 10 60 0x1344c12c4410c400f4380dc421043e0fc3c0ec3a0e4340d436050100380d0180500002006308be2e8b62c8ae2a8a62889e268962488e228561484e128461083e0e8360c82e0a81a0480e02 ++
      wordBlock 10 60 0x3c4f33c8ee3a8eb3c0ef3b4ec3a4d3350d2324ca338cd32ccc320c4308c12f8bf2f4bc2ecba300b82e4b72d8b52acac2d0b32c8b12c0af2b8ad2a4aa2a0511385013c4a124461204711452 ++
      wordBlock 10 60 0x76583609815fd805ed7a5e5785f17d615845f9775d9755c16e5bd725c56d5a96959d665ad6858d745cd6c591655893d4f1364dd3549d2e4b52c4a92b4a52849523491263dcf63d0f83e4f5 ++
      wordBlock 10 60 0x9525a9625995e5294e4f936519424e9322087a1c8761b86a198861f8621785a0981602806037fdfe801fd7f1f47c9f37b9e27b5ec7a9eb795e478de979de8799dd771db769d877de1781de ++
      wordBlock 10 60 0x2749e2709b26893250992449224097258952608d2388f2288921c882148620c8420881230801fc8b1f87d1d47c1d0731e87b1c8711e0761dc791c06f1b8130480c02c09028010000295656 ++
      wordBlock 10 60 0x6a5a8679a669d9d4ed3a4d1334c9214891e4811d47d1c46d1a45d184651043d16451154391244513435074210c42d0a4250635cd6354cc32cc9328cd338c7318a7298a02849f294a3290a2 ++
      wordBlock 10 60 0x801ff7edfa7ddf97e1cc72dd7759d5751cf735ce749d174dd070dc2729c9705c871dc6715c46e9bb6e5bf701b86d1b56cdb66ddbe6f5bc6c5b26c1a3689a1695a4681ac6bdaa6adae6b59f ++
      wordBlock 10 33 0x24b92a4691e4992245912439023f90a418fa3d8f2398ea388de368d6348ee338ca318220780603809fe).toArray

theorem row1812_length : List.length BetaIrreducible7Expanded.m1812.bad = 633 := by decide +kernel

theorem row1812_window0 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 0 100 = true := by decide +kernel

theorem row1812_window1 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 100 100 = true := by decide +kernel

theorem row1812_window2 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 200 87 = true := by decide +kernel

theorem row1812_window3 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 287 70 = true := by decide +kernel

theorem row1812_window4 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 357 59 = true := by decide +kernel

theorem row1812_window5 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 416 53 = true := by decide +kernel

theorem row1812_window6 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 469 48 = true := by decide +kernel

theorem row1812_window7 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 517 44 = true := by decide +kernel

theorem row1812_window8 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 561 41 = true := by decide +kernel

theorem row1812_window9 : Scalars.locatedWindow BetaIrreducible7Expanded.m1812.bad beta1betaModes.m1812.bad row1812_addresses 602 31 = true := by decide +kernel

theorem row1812 : Scalars.Receipt GateBits.models[3]! 1812 beta1betaModes.m1812.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible7Modes.m1812) (expanded := BetaIrreducible7Expanded.m1812.bad)
    (ids := BetaPrefixes.p331) (addresses := row1812_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible7Book.complete1812
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1812_window0 row1812_window1) row1812_window2) row1812_window3) row1812_window4) row1812_window5) row1812_window6) row1812_window7) row1812_window8) row1812_window9); rw [row1812_length]; exact h))

theorem row1818 : Scalars.Receipt GateBits.models[3]! 1818 beta1betaModes.m1818.bad :=
  ScalarOrbit3x1818.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible3Book.complete1818

end Seven.GateSheet.BetaScalarReceipts29
