module

public import Draft.Core.GateRowsData.ScalarOrbit3x2782Join
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaIrreducible4Book
public import Draft.Core.GateRowsData.BetaIrreducible4Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts49

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2772_addresses : Array Nat := (wordBlock 10 60 0x22c8a2248821c862148420c82204801fc7e0cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c1202c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x3d4f43ccf23c4f03bcee3b4ec2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c ++
      wordBlock 10 60 0x6559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad064150440d02405003fcfe3f4fc3ecfa3e4f83dcf6 ++
      wordBlock 10 60 0x8962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881dd5751d3749d1741cf6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d96 ++
      wordBlock 10 60 0xa027f9fa7d9f27b9ea799e2779da759d2739ca719c26f93e4e9364c92e4a9264891e469164490e42906408fe3e8f63c8ee3a8e6388de368d6348ce328c6308be2e8b62c8ae2a8a62889e26 ++
      wordBlock 10 60 0x184601dc761d4741c4701b86f1b46c1a86b1cc721a4681745c1785f044100380f0340c004000100500803a6a99a6297a5a95a5293a4a91a428fa3a8da328ba2a89a2287a1a85a1283a0a81 ++
      wordBlock 10 60 0x328cb31cc6314c43acea3a4e8398e439ce536cda364d8354d435cd634cd2304bf2f8c3308c02348c21c86204801fc7e23c8e22c8a2208921484208831f47c1ec7a1e47819c661946418c62 ++
      wordBlock 10 60 0x5cd7160d8762186615846097a5c96d5b96b5b1705bd6a5a56057d59561575595555153549515416458d615896859d655995e5755b5695c38ce2384e0374dc378df324c8344d0338cf334cc ++
      wordBlock 10 60 0x83e128460e8360380a058120680600725ca71dc8715c6711c3709c1701bf6f9bd6f1b86e5bb6e9cc72dcd739b16c1af6b9b56d1b36c9ac6b5b66dd7e5fd7d5f1816017b5d1795e1775d975 ++
      wordBlock 10 60 0x9926398a5f97a619825d9725b96a6e9b6599625795a559525394a509462589a2488e22886278a216856138521a8661885e0a8260c82e0881e2e8b62c8ae298aa308be2087e1e8761c86e10 ++
      wordBlock 10 60 0xe438008030000101404c4311c3f0ec330dc2f0ac1f08c1b05c26f8bf6fcbeefabe6f4bd700c06ffbfb04c0f02bdaf7bbeeebc6f0ba2e9b9ae7bcef2bb6ecbaeea9ae6a9b2699a26799666 ++
      wordBlock 10 60 0x41d0b4290921c8623c8e21484208832348c204801f87f22c8a2248813c4e1344c12c4a1144410c421244811c46104400f83f1685b16059158571505514c52144500f43c0e83b0dc360d035 ++
      wordBlock 10 60 0x5154450d3e4f5384dd354d93c4ed394e94d5314b5254a4a9294b12b4a12749526491234852247d204751e46d1c46117469194d1334c9314c12d4bd2e4410f4390d44d14459154491143108 ++
      wordBlock 10 60 0x7c1e3789e5791ed7b1ee7bddd771db769e1781df779d7759d8765775e1765d5745e5736118361d8861985609726017f5f97d5f1815ed715e96c5ad6f5c16d5b94851d4f53942505404fd46 ++
      wordBlock 10 60 0x8661885e1585a298aa2f8c22e8b62c8ae128461083e0e8362488e228862889e2589a0a8260c82e0881e1e8762087e1c86dff7f9fd7f1fb7e5fa7a9eb7a1e979de67e1f77d9f57d1f37c9f1 ++
      wordBlock 10 60 0xb8ad0b3ecbb32ceb36c9b2ac8b7edeb06c0afebeb12c5b1ec6b0ac3aeebaaf6bcabaadaaeacaaaa9ae2b6adeb5ae6b2ac6b4acea8a9ea5a9aafac2a0a7e9ea76a4a8ea2a869ba721484e1a ++
      wordBlock 10 18 0xb76dcb6edab66d8b5ed6b4ed4b46d2b56e1b96e4b82e3).toArray

theorem row2772_length : List.length BetaIrreducible4Expanded.m2772.bad = 978 := by decide +kernel

theorem row2772_window0 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 0 100 = true := by decide +kernel

theorem row2772_window1 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 100 100 = true := by decide +kernel

theorem row2772_window2 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 200 87 = true := by decide +kernel

theorem row2772_window3 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 287 70 = true := by decide +kernel

theorem row2772_window4 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 357 59 = true := by decide +kernel

theorem row2772_window5 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 416 53 = true := by decide +kernel

theorem row2772_window6 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 469 48 = true := by decide +kernel

theorem row2772_window7 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 517 44 = true := by decide +kernel

theorem row2772_window8 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 561 41 = true := by decide +kernel

theorem row2772_window9 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 602 39 = true := by decide +kernel

theorem row2772_window10 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 641 36 = true := by decide +kernel

theorem row2772_window11 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 677 35 = true := by decide +kernel

theorem row2772_window12 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 712 33 = true := by decide +kernel

theorem row2772_window13 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 745 32 = true := by decide +kernel

theorem row2772_window14 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 777 30 = true := by decide +kernel

theorem row2772_window15 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 807 29 = true := by decide +kernel

theorem row2772_window16 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 836 28 = true := by decide +kernel

theorem row2772_window17 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 864 28 = true := by decide +kernel

theorem row2772_window18 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 892 27 = true := by decide +kernel

theorem row2772_window19 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 919 26 = true := by decide +kernel

theorem row2772_window20 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 945 25 = true := by decide +kernel

theorem row2772_window21 : Scalars.locatedWindow BetaIrreducible4Expanded.m2772.bad beta1betaModes.m2772.bad row2772_addresses 970 8 = true := by decide +kernel

theorem row2772 : Scalars.Receipt GateBits.models[3]! 2772 beta1betaModes.m2772.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible4Modes.m2772) (expanded := BetaIrreducible4Expanded.m2772.bad)
    (ids := BetaPrefixes.p33) (addresses := row2772_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible4Book.complete2772
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2772_window0 row2772_window1) row2772_window2) row2772_window3) row2772_window4) row2772_window5) row2772_window6) row2772_window7) row2772_window8) row2772_window9) row2772_window10) row2772_window11) row2772_window12) row2772_window13) row2772_window14) row2772_window15) row2772_window16) row2772_window17) row2772_window18) row2772_window19) row2772_window20) row2772_window21); rw [row2772_length]; exact h))

theorem row2782 : Scalars.Receipt GateBits.models[3]! 2782 beta1betaModes.m2782.bad :=
  ScalarOrbit3x2782.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible18Book.complete2782

end Seven.GateSheet.BetaScalarReceipts49
