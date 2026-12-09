module

public import Draft.Core.GateRowsData.ScalarOrbit3x3322Join
public import Draft.Core.GateRowsData.BetaIrreducible17Book
public import Draft.Core.GateRowsData.BetaIrreducible17Expanded
public import Draft.Core.GateRowsData.BetaIrreducible6Book
public import Draft.Core.GateRowsData.BetaIrreducible6Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts66

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3322 : Scalars.Receipt GateBits.models[3]! 3322 beta1betaModes.m3322.bad :=
  ScalarOrbit3x3322.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible17Book.complete3322

def row3324_addresses : Array Nat := (wordBlock 10 60 0x1b86d1b06b1a8691a0671986519063188610dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0801c0600400 ++
      wordBlock 10 60 0x4a9294a1274992549123489214811f4791d4711b4691946117405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4e438ce23847d1f07b1e8791e0771d8751d0731c8711c06f ++
      wordBlock 10 60 0x7a5e879de6795e478de2785e077dde775dc76dda755d2745d073dce725c871dc6715c470dc2521475194551143509415013f4f93d4f13b4e9394e1374d9354d1334c9314c12f4b92d4b12b ++
      wordBlock 10 60 0xaa6a8a5e96a5694a4e92a4690a3e8ea368ca2e8aa2688a0e828fe3e8f63c8ee3a8e6388de3681e068160480e02806007fdfe7f5fc7edfa7e5f87ddf67d5f47cdf27c5f07bdee7b5ec7adea ++
      wordBlock 10 60 0xec49120451103f0f841100390e00b0280901404b56d4b4ed2b46d0b3eceb36ccb2ecab26c8b1ec6b16c4b0ec2b06c0afebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaa ++
      wordBlock 10 60 0x3a4dc36cd5358d835cd033cd3350d2344e037cde374da364ce334cb328c9320c7318cc314c4168591405114c55150521344c1805f1705e1745b160571584f1384b12847118431083a0f43c ++
      wordBlock 10 60 0x6fdbe6ddb66d5ab6b1b06c9b16bdae6b5a66959e6819f66d9a64d92691a3689a16759c655946659865d9664590455164491444d1143d104350e4310a42d094210641d044150240ceb3b0ea ++
      wordBlock 10 60 0x8aa2b8a62889e268b62c87e1e8862086e1a8561483e0e8461082e0a85e168661884e128360c82608765d474dce741cf729cb715c470dc271dc66edbd6f1ba6e5b86d1b36a9a96a1a7705c0 ++
      wordBlock 10 60 0xc8720c7b1fc6b1bc5b17c9724c8b23c731dc6319c5315a9aa5a8aa1a9ea3a929ea829fa769ca6a9ba6698a1e86a06809fa7f9f67c9ee7a9e2798be2e8c6308962488e228761c8d6348ce32 ++
      wordBlock 10 60 0x2809d250932489a26491240872188f2388420c822148d230812008a22c892207f1f80d0380c00c02cf33dcff3ecc730cbb2fca329d0341ce337ce736cd733cd332cef3acb72bcb32ac9b27 ++
      wordBlock 10 60 0x5515554d525455053d4c52d4e5354a524e6394e73a0ba2ecc0304c230cb72d8b52d0b82e4be2fcbd2f0b32c8b02c4af2b8ab2b0aa2a4ad29ca826097294a628ca2290a1258952709b27c9e ++
      wordBlock 10 60 0x715c45f97d5fd7c6058063d8e5e5785ed7a62d8a6358c5dd765d58661d8460d8560989621745cd66595645c97158d625b96d5c16f585605a56a5a1675b16b57d5e55d5656d5a561595755c ++
      wordBlock 10 60 0x9ba6f97a5f986609aa6b9b66c9725d99a679a6689565795a5496e5a9665898a639966494a5391a4793a4f946509124592a4b9364c90a439224990241761d7759cf739d0731cd70dc271dc6 ++
      wordBlock 10 60 0xbf6fbbf2fac0b03c0700bfefec330dc2f0abe6f8bb6ecbbeeebdef6baeeabcef2bd6f4ba6e8bc6f0b9ee6b8ae1b82dfb96e4b8edcb7addb6adbb62d9b5ed6a16849de769ce759d2729c670 ++
      wordBlock 10 12 0xc2708c1f06c4710c4f12c1704c3f0e).toArray

theorem row3324_length : List.length BetaIrreducible6Expanded.m3324.bad = 852 := by decide +kernel

theorem row3324_window0 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 0 100 = true := by decide +kernel

theorem row3324_window1 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 100 100 = true := by decide +kernel

theorem row3324_window2 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 200 87 = true := by decide +kernel

theorem row3324_window3 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 287 70 = true := by decide +kernel

theorem row3324_window4 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 357 59 = true := by decide +kernel

theorem row3324_window5 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 416 53 = true := by decide +kernel

theorem row3324_window6 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 469 48 = true := by decide +kernel

theorem row3324_window7 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 517 44 = true := by decide +kernel

theorem row3324_window8 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 561 41 = true := by decide +kernel

theorem row3324_window9 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 602 39 = true := by decide +kernel

theorem row3324_window10 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 641 36 = true := by decide +kernel

theorem row3324_window11 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 677 35 = true := by decide +kernel

theorem row3324_window12 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 712 33 = true := by decide +kernel

theorem row3324_window13 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 745 32 = true := by decide +kernel

theorem row3324_window14 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 777 30 = true := by decide +kernel

theorem row3324_window15 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 807 29 = true := by decide +kernel

theorem row3324_window16 : Scalars.locatedWindow BetaIrreducible6Expanded.m3324.bad beta1betaModes.m3324.bad row3324_addresses 836 16 = true := by decide +kernel

theorem row3324 : Scalars.Receipt GateBits.models[3]! 3324 beta1betaModes.m3324.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible6Modes.m3324) (expanded := BetaIrreducible6Expanded.m3324.bad)
    (ids := BetaPrefixes.p331) (addresses := row3324_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible6Book.complete3324
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3324_window0 row3324_window1) row3324_window2) row3324_window3) row3324_window4) row3324_window5) row3324_window6) row3324_window7) row3324_window8) row3324_window9) row3324_window10) row3324_window11) row3324_window12) row3324_window13) row3324_window14) row3324_window15) row3324_window16); rw [row3324_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts66
