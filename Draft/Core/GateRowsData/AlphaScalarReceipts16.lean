module

public import Draft.Core.GateRowsData.AlphaIrreducible12Book
public import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts16

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1092_addresses : Array Nat := (wordBlock 10 60 0x14c521445013c4e1344c12c4a124480bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x38ce2384e037cde374dc36cda364d835cd6354d434cd2344d033caa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c8621484 ++
      wordBlock 10 60 0x61183609816017f5f97d5f17b5e9795e1775d9755d1735c9665956458d625856057d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a5254851d46515443a4e839ce6394e4 ++
      wordBlock 10 60 0x85a158521384a118420f83a0d831f27c5f07bdee7b5ec7adea7a5e879de6795e478de2785e077dde775dc76dda765d875dd6755d474dd2745d073dce735cc72dca725c8629896218761985 ++
      wordBlock 10 60 0xf83d11c46110450c03c0ec3a0e4370d4380d8340c8330c41505c160380d03014048130440f0400a0200602c0901c0300801000050122789a258922388a218821f87a1d8721b86a1986217 ++
      wordBlock 10 60 0x4bd304b52c2f0cd338cb328cc324c6320c7314c230cc1300bf310be2f4bb2e8b92e0b72d8b32c8b12bcae2b4b42d4b02b0ab210862147f2007e1f483208811f07b1e8791e043104421003f ++
      wordBlock 10 60 0x6c1af5c5705bd6e5b56c5ad695a1675a95454d525455053d4e5354c52d4a5254851d5b5695956157559555114651541501435093d4f13f4f93b4e9394cd314c92e4ad2a4a5364e1374d135 ++
      wordBlock 10 60 0x801ff82a0982e0781a057f1f67d5fd7edfa7e5f77e1f47cdd8759d4765d7755d1741ce735cb74dd273dcc725c8729be70dc271dc6715c4705bf701bd6f1bb6e9b96e1b66d5b46ddb36c9b1 ++
      wordBlock 10 60 0x154540581505c1103c100380c0341404c120200b01c0a01809004000140400c029de789da749d6739c6709ca6e9be6d9b26a9ae689a66699e65992619825f98e6297a5d8220480e01809fe ++
      wordBlock 10 60 0x3fd003f4fe3f0fb3e8f93d0f33c8f13e0f73d8f03bcee3b4ec3d4eb3a885210861cc741c4721dc761d4701bc6e1b46c19c6519863190621846a1ac691a06017c5e1745c16c581685915857 ++
      wordBlock 10 60 0x5254851d5b56959561575595555153549515414f539455114649d264952848d22491214811f4791544d1447511449104691c46d194610f439174590d42d0c4210a42507415044190340502 ++
      wordBlock 10 60 0x8a628759d9755d8751d7739cd74dd2731d1741cb73dc8729c96b9ad6b1ab6a9a96a1a7699a5679a4689a3681a16759b6719f6699965d986599565193649916418f6318e6358b5354c52d4a ++
      wordBlock 10 51 0x25b96a5c9665895a57956549465394a5093a4f9364c92a4b916449224991e4390a46906369023f8fa3d8f23b8ea398e2378d6338d22c8ae2a8ca318c22f8ba2d).toArray

theorem row1092_length : List.length AlphaIrreducible12Expanded.m1092.bad = 771 := by decide +kernel

theorem row1092_window0 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 0 100 = true := by decide +kernel

theorem row1092_window1 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 100 100 = true := by decide +kernel

theorem row1092_window2 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 200 87 = true := by decide +kernel

theorem row1092_window3 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 287 70 = true := by decide +kernel

theorem row1092_window4 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 357 59 = true := by decide +kernel

theorem row1092_window5 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 416 53 = true := by decide +kernel

theorem row1092_window6 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 469 48 = true := by decide +kernel

theorem row1092_window7 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 517 44 = true := by decide +kernel

theorem row1092_window8 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 561 41 = true := by decide +kernel

theorem row1092_window9 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 602 39 = true := by decide +kernel

theorem row1092_window10 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 641 36 = true := by decide +kernel

theorem row1092_window11 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 677 35 = true := by decide +kernel

theorem row1092_window12 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 712 33 = true := by decide +kernel

theorem row1092_window13 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1092.bad alpha1betaModes.m1092.bad row1092_addresses 745 26 = true := by decide +kernel

theorem row1092 : Scalars.Receipt GateBits.models[1]! 1092 alpha1betaModes.m1092.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible12Modes.m1092) (expanded := AlphaIrreducible12Expanded.m1092.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1092_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible12Book.complete1092
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1092_window0 row1092_window1) row1092_window2) row1092_window3) row1092_window4) row1092_window5) row1092_window6) row1092_window7) row1092_window8) row1092_window9) row1092_window10) row1092_window11) row1092_window12) row1092_window13); rw [row1092_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts16
