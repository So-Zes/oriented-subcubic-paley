module

public import Draft.Core.GateRowsData.AlphaIrreducible4Book
public import Draft.Core.GateRowsData.AlphaIrreducible4Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts4

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row444 : Scalars.Receipt GateBits.models[1]! 444 alpha1betaModes.m444.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m444) (expanded := AlphaIrreducible4Expanded.m444.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible4Book.complete444
    (by decide +kernel) (by decide +kernel)

theorem row450 : Scalars.Receipt GateBits.models[1]! 450 alpha1betaModes.m450.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m450) (expanded := AlphaIrreducible4Expanded.m450.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible4Book.complete450
    (by decide +kernel) (by decide +kernel)

theorem row460 : Scalars.Receipt GateBits.models[1]! 460 alpha1betaModes.m460.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m460) (expanded := AlphaIrreducible4Expanded.m460.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible4Book.complete460
    (by decide +kernel) (by decide +kernel)

theorem row462 : Scalars.Receipt GateBits.models[1]! 462 alpha1betaModes.m462.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m462) (expanded := AlphaIrreducible4Expanded.m462.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible4Book.complete462
    (by decide +kernel) (by decide +kernel)

theorem row468 : Scalars.Receipt GateBits.models[1]! 468 alpha1betaModes.m468.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m468) (expanded := AlphaIrreducible4Expanded.m468.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible4Book.complete468
    (by decide +kernel) (by decide +kernel)

theorem row581 : Scalars.Receipt GateBits.models[1]! 581 alpha1betaModes.m581.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m581) (expanded := AlphaIrreducible4Expanded.m581.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 6 48 0x9237e279d71b6a1819617581a6896fbadb2baa798a2481c25544d24503ce34c2c61440c0).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible4Book.complete581
    (by decide +kernel) (by decide +kernel)

def row583_addresses : Array Nat := (wordBlock 8 60 0x7f7c7b7a7978636261605f5e5d565554535251333231302f2e2d2c2b1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x7a767574737772715b5c5a5958574d4b49504f4e4c4a48282725212a292624232220100f110a090b0403051312140d0c0e0706080100028c8b888780 ++
      wordBlock 8 60 0x6b6c6a66656968676442474145444640433f38373e363d3c353b3a3934090b0a1214130608070f11100305040c0e0d00020192918a8986857e7d7978 ++
      wordBlock 8 15 0x908f8e8d84838281787a79706f6e6d).toArray

theorem row583_length : List.length AlphaIrreducible4Expanded.m583.bad = 195 := by decide +kernel

theorem row583_window0 : Scalars.locatedWindow AlphaIrreducible4Expanded.m583.bad alpha1betaModes.m583.bad row583_addresses 0 100 = true := by decide +kernel

theorem row583_window1 : Scalars.locatedWindow AlphaIrreducible4Expanded.m583.bad alpha1betaModes.m583.bad row583_addresses 100 95 = true := by decide +kernel

theorem row583 : Scalars.Receipt GateBits.models[1]! 583 alpha1betaModes.m583.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m583) (expanded := AlphaIrreducible4Expanded.m583.bad)
    (ids := AlphaPrefixes.p31) (addresses := row583_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible4Book.complete583
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row583_window0 row583_window1); rw [row583_length]; exact h))

theorem row589 : Scalars.Receipt GateBits.models[1]! 589 alpha1betaModes.m589.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m589) (expanded := AlphaIrreducible4Expanded.m589.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 6 60 0xbe9aaba2db2798c38d289207eb9e3bdf6d5c6da65e7585cd30e2c51039648e28607d65544d24503ce34c182040 ++
      wordBlock 6 6 0xd33cb1bb0).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible4Book.complete589
    (by decide +kernel) (by decide +kernel)

theorem row599 : Scalars.Receipt GateBits.models[1]! 599 alpha1betaModes.m599.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m599) (expanded := AlphaIrreducible4Expanded.m599.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 7 60 0xb76acd83e78e1d3668b993058a942680902e5bb6ec68cd93160bd72d58ad529509d325488d121224078e1a3058a12203860a10180 ++
      wordBlock 7 60 0xedd7a739f3a6d7ad325ca93223c68b56a53a54684480fe1c27cf5e3b6ce9cb86f05a81efc786fd5a745fd79f365c98f161c17aedc).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible4Book.complete599
    (by decide +kernel) (by decide +kernel)

theorem row601 : Scalars.Receipt GateBits.models[1]! 601 alpha1betaModes.m601.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible4Modes.m601) (expanded := AlphaIrreducible4Expanded.m601.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 5 33 0x17c5ab4994c01075983dcd3a02014a2c5a92418820).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible4Book.complete601
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts4
