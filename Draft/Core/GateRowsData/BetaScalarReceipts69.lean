module

public import Draft.Core.GateRowsData.ScalarOrbit3x3484Join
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

namespace Seven.GateSheet.BetaScalarReceipts69

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3484 : Scalars.Receipt GateBits.models[3]! 3484 beta1betaModes.m3484.bad :=
  ScalarOrbit3x3484.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible17Book.complete3484

def row3486_addresses : Array Nat := (wordBlock 10 60 0x1986519063188611805f1785d1705b1685916057158551502c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c0600400 ++
      wordBlock 10 60 0x4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcf23c4f03bcee3b4ec3acea3a4e839cd6354d434cd2344d0334cc31cc6314c430cc2304c01a8691a067 ++
      wordBlock 10 60 0x795e478de2785e077dde775c871dc6715c470dba6e5b86ddb66d5b46cdb26c5b06bdae6b59865d966559464d9262d8a6258861d866158460d82605804952448d224852047d1e4751c46d1a ++
      wordBlock 10 60 0x9d6749ce729c6709be6e9b66c9ae6a9a66899e669966498e629866097e5e9765c96e569565093e1083e0e8360c82e0a8260881e068160480e02806007fdfe7f5fc7edfa7e5ea7a5e879de6 ++
      wordBlock 10 60 0x108410f83d0e8390d8350c02f0f03b0e0370c8310d0330b82d00c02b12c3b0ac1b02bfafabdaf2bbaeab9ae2b7adab5ad2b3acab1ac2afabaada0e82a06809fe7e9f67c9ee7a9e6789de76 ++
      wordBlock 10 60 0x3cce2384e6394e438ce033cce32cca304c0314c430cc22ecba2f4bc2e4b42c8b32c4b62d4bf2f8b82dcb02bcad2b8ac2acaa2a44c12c4410c4811c46114400fc53148501444f1384d12849 ++
      wordBlock 10 60 0x6358c6459060d8260580615845f57b5f17a5e5785dd735d16b5b17e5fd755d9725c56f5c16e5b5695a9655995f5815b571675a16458d615895d57959568fc3ecfe3f4f83dcf93e8f63d4f4 ++
      wordBlock 10 60 0x9324992a43912429063d8fa398ea389023f8f23b8ddef7b9f07b5f77e1f37d1f27c5f57d9ec7adda765d875ddc76dbe6f5bc6edc1701c26fdb06bdae6b5b26c5aa6a5a869dac6ada663d8e ++
      wordBlock 10 60 0xc2b0bc330dc2309c1f06aa6a8aaaa7a9aa3a8aa1a769ca7a9bab2aba96a4a829fa669aa6297a5696a4690a368ca2287a5293a4a8fa3a8ba2a89a1a85a125a966529464b91e4891a459364e ++
      wordBlock 10 60 0x25893248812088e23c8d230912407f2008b2248822887218851f47e20c841ec7c1c4721e47a1bc701dc781b46e1cc741d8751ac6c01404c6319c6b1bc3b0fc771cc5315c4f12c5b17c4311 ++
      wordBlock 10 60 0x4e13f4f9354d1374d93d4f1334c92d4b12f4b92b4a9314c1294a12649cdd370db368df378d9360d7324c830cc2304c0314c42a0a7298a52909c26c9d2689f278a3288a1280992609425497 ++
      wordBlock 10 60 0x725d073dcc739cd72dae6b5b26c5b06bda1681a5691a36899f669996799d6719b605806158460d825394d52d4c529495215855d4751956555455115053d5454953545435093b4e94150139 ++
      wordBlock 10 60 0xb4ed2b46c9b22d0b3eceb1ec6b16579625494e318d6368be308d2338ca2e8b62c8ae298aa2889e2288620896268922387e1c87a1d86e1a86613852178621685612845d2745d6755d474dca ++
      wordBlock 10 54 0xbfaffc0301bf2fdc1704bdaf7beafbbe6f8c0f02bc2efbd2f5bcaf3bc6eeb92e6b96e3b8aedbb2ebb7ee1b82debaae9b76dcba2e7b62d9b6edab5ed6b36ccb56d4b2eca).toArray

theorem row3486_length : List.length BetaIrreducible6Expanded.m3486.bad = 834 := by decide +kernel

theorem row3486_window0 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 0 100 = true := by decide +kernel

theorem row3486_window1 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 100 100 = true := by decide +kernel

theorem row3486_window2 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 200 87 = true := by decide +kernel

theorem row3486_window3 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 287 70 = true := by decide +kernel

theorem row3486_window4 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 357 59 = true := by decide +kernel

theorem row3486_window5 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 416 53 = true := by decide +kernel

theorem row3486_window6 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 469 48 = true := by decide +kernel

theorem row3486_window7 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 517 44 = true := by decide +kernel

theorem row3486_window8 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 561 41 = true := by decide +kernel

theorem row3486_window9 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 602 39 = true := by decide +kernel

theorem row3486_window10 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 641 36 = true := by decide +kernel

theorem row3486_window11 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 677 35 = true := by decide +kernel

theorem row3486_window12 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 712 33 = true := by decide +kernel

theorem row3486_window13 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 745 32 = true := by decide +kernel

theorem row3486_window14 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 777 30 = true := by decide +kernel

theorem row3486_window15 : Scalars.locatedWindow BetaIrreducible6Expanded.m3486.bad beta1betaModes.m3486.bad row3486_addresses 807 27 = true := by decide +kernel

theorem row3486 : Scalars.Receipt GateBits.models[3]! 3486 beta1betaModes.m3486.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible6Modes.m3486) (expanded := BetaIrreducible6Expanded.m3486.bad)
    (ids := BetaPrefixes.p331) (addresses := row3486_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible6Book.complete3486
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3486_window0 row3486_window1) row3486_window2) row3486_window3) row3486_window4) row3486_window5) row3486_window6) row3486_window7) row3486_window8) row3486_window9) row3486_window10) row3486_window11) row3486_window12) row3486_window13) row3486_window14) row3486_window15); rw [row3486_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts69
