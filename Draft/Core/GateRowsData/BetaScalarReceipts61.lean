module

public import Draft.Core.GateRowsData.BetaIrreducible13Book
public import Draft.Core.GateRowsData.BetaIrreducible13Expanded
public import Draft.Core.GateRowsData.BetaIrreducible1Book
public import Draft.Core.GateRowsData.BetaIrreducible1Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts61

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3246_addresses : Array Nat := (wordBlock 10 60 0x294a428ca226097258922449023c8e234461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0741c06c1a0641805c160541404c120280400c0200400 ++
      wordBlock 10 60 0x51143509415013f4f92e4b52c4ad2a4a52849d264952448d2248520474f03bcee3b4ec3acea3a4e839ce6394e438cd2344d033cce334cc32cca324c831cc6314c430cb22c4b02bcae29ca6 ++
      wordBlock 10 60 0x79de6795e478de2785e077dde775dc76dda765d875dca725c871dc6715c470dc2705c06fdb46cdb26c5ae6b55d5715b56959561575595555153549515414f5394d5314b529495214751945 ++
      wordBlock 10 60 0x238892288b2208420883200811ec7a1e47823087218851f47e1fc7c1d8741c4771d4731c87009020088210a02909c260942307c1e044080140901c067cdf27c5f07bdee7b5ec7adea7a5e8 ++
      wordBlock 10 60 0x4c53d4dd354e1394d9344c12f4791845915449114411c46d1a4651744d1443cde380df36cdc35cd5364d8358e2384dd368d3350c2304be300bf2acad2b0a82a8a927ca128093254942348f ++
      wordBlock 10 60 0x87a1d88a2087dd6755d1751d3749cd739cc741cf72dbd6edbe6f1b06bdaa6a5ab6899f6819c691a36859e6759b659956659865dac699a76a1a56699264d9163d90635946393c4e93b4cd32 ++
      wordBlock 10 60 0x1805e1a85d1705b19c681a4661585a154591505716053128511405213c4e1344b13049120470400d0300f02c0e8c2318a6278aa28892238e2358da338e6378d2328b62c8ba2f8ae2589a21 ++
      wordBlock 10 60 0x4350e4110540d0c4250a42d0242107404fa3e4fb3fd003e0f53dcf43d8fe3f4f33f0f23c4bc2f4ba2e4bb2dcb62e0b42ccb52749c2789a2649b2388d23c6518c641886f1b46e1b06b1845f ++
      wordBlock 10 60 0x7e5f77d9f47d5b86e9b96ddb56d9805f97f6198c62d856258a6118861d835e57d5f17b5e9825e1775d975605705bd6e5d1735b5725c5695a1675ad6c5996a5856558d64581625795f47d06 ++
      wordBlock 10 36 0x83a0d8721986e1a8320b8521885e1385a128561181a0a8220981e0f8420480e0281600805fb7fdfa7f9fd7f1f8).toArray

theorem row3246_length : List.length BetaIrreducible13Expanded.m3246.bad = 576 := by decide +kernel

theorem row3246_window0 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 0 100 = true := by decide +kernel

theorem row3246_window1 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 100 100 = true := by decide +kernel

theorem row3246_window2 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 200 87 = true := by decide +kernel

theorem row3246_window3 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 287 70 = true := by decide +kernel

theorem row3246_window4 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 357 59 = true := by decide +kernel

theorem row3246_window5 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 416 53 = true := by decide +kernel

theorem row3246_window6 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 469 48 = true := by decide +kernel

theorem row3246_window7 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 517 44 = true := by decide +kernel

theorem row3246_window8 : Scalars.locatedWindow BetaIrreducible13Expanded.m3246.bad beta1betaModes.m3246.bad row3246_addresses 561 15 = true := by decide +kernel

theorem row3246 : Scalars.Receipt GateBits.models[3]! 3246 beta1betaModes.m3246.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible13Modes.m3246) (expanded := BetaIrreducible13Expanded.m3246.bad)
    (ids := BetaPrefixes.p332) (addresses := row3246_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p332 BetaIrreducible13Book.complete3246
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3246_window0 row3246_window1) row3246_window2) row3246_window3) row3246_window4) row3246_window5) row3246_window6) row3246_window7) row3246_window8); rw [row3246_length]; exact h))

def row3249_addresses : Array Nat := (wordBlock 10 60 0x21c862148420c822044d1304b128491204711845110431084109c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x46d1a4651845d164551444d124451043d0e4350c42cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bc9a2649825c962549424c922449023c8e2348c22c8a22488 ++
      wordBlock 10 60 0x65d966559464d926459063d8e6358c62d8a6258861d866158460d4a5254851d465154450d42505404fd3e4f53c4ed3a4e5384dd364d5344cd2a4a52849d264952448d224852047d1e4751c ++
      wordBlock 10 60 0xc4300bc2e0b02b0a4330c8350d02a0a00801c060300e0340a0240b004000140400c02741cf739cd731cb729c9721c7719c5711aa6a5a869da6695a468da2685a067d9e6759c66d9a66598 ++
      wordBlock 10 60 0x3f0fb3e0f73d8f33f8f43d4ab2a8a6294ae2b4ac2a4a829ca428c9e2809f2749c288a126c8521086204832087d1f07b1f8801fc7a1e4741dc761e0750f43c0ec370e4381003f0f83a0d82d ++
      wordBlock 10 60 0x5e5765d56d5bd6e5d1735c5725c16c5ad324c5304bd2d4b12e4ad214791a46d2247d204751c4611746513451104450e459154490f4310b4350a41507419004110340901421093fcfa3e4fd ++
      wordBlock 10 60 0x7fdfc7edfa7e5fe7f5f77e1bb6e9b96f1b770dc2705c06fdbd6f9b86d9b16c9b06b9ad6b1b46cdb56bdab63d8e6358c645906218761983615846298962d805fd7e5dd78609815f57c5ed7a ++
      wordBlock 10 60 0x2088120c6f1b86d1b0731c8711c0681ac6a1a467198651905f1846018c5e1746217050150531485116c5a13c5815c56164551380a0240b0180801c0e0340c00c02004000140480e0280600 ++
      wordBlock 10 60 0x46111441154590f44d144391242d0d430ef3c0f23c4ec3acea3b4ee3a0e939cdd370e0378df398e5390db38ce1388d6354d434cda364d8348d135ccd330cf338d032cca324c831c8421885 ++
      wordBlock 10 60 0x75dd16358c6459063d8e60d856118b6298961d866216a5a56857d6059d665956458d615895a56d5e5755c561595595755553551525455053d4c52d4d5391e4891c4752146d1a47d2045d19 ++
      wordBlock 10 36 0x7d5f67c9f37d1ee7c5ef7c1ed7b1eb7a9e879de67a5e2795e4785e077dde775e3771d6755db751d3749d9761da).toArray

theorem row3249_length : List.length BetaIrreducible1Expanded.m3249.bad = 636 := by decide +kernel

theorem row3249_window0 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 0 100 = true := by decide +kernel

theorem row3249_window1 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 100 100 = true := by decide +kernel

theorem row3249_window2 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 200 87 = true := by decide +kernel

theorem row3249_window3 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 287 70 = true := by decide +kernel

theorem row3249_window4 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 357 59 = true := by decide +kernel

theorem row3249_window5 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 416 53 = true := by decide +kernel

theorem row3249_window6 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 469 48 = true := by decide +kernel

theorem row3249_window7 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 517 44 = true := by decide +kernel

theorem row3249_window8 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 561 41 = true := by decide +kernel

theorem row3249_window9 : Scalars.locatedWindow BetaIrreducible1Expanded.m3249.bad beta1betaModes.m3249.bad row3249_addresses 602 34 = true := by decide +kernel

theorem row3249 : Scalars.Receipt GateBits.models[3]! 3249 beta1betaModes.m3249.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible1Modes.m3249) (expanded := BetaIrreducible1Expanded.m3249.bad)
    (ids := BetaPrefixes.p33) (addresses := row3249_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible1Book.complete3249
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3249_window0 row3249_window1) row3249_window2) row3249_window3) row3249_window4) row3249_window5) row3249_window6) row3249_window7) row3249_window8) row3249_window9); rw [row3249_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts61
