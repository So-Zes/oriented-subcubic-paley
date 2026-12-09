module

public import Draft.Core.GateRowsData.AlphaIrreducible15Book
public import Draft.Core.GateRowsData.AlphaIrreducible15Expanded
public import Draft.Core.GateRowsData.AlphaIrreducible16Book
public import Draft.Core.GateRowsData.AlphaIrreducible16Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts29

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1581_addresses : Array Nat := (wordBlock 8 60 0x33302f2e2d2c2b2a292805015554535251504f4e4d4c4b4a27262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060200 ++
      wordBlock 8 60 0x6463686766657473627261605f5e5d5c565b5a59575804038d8c8988868f8e8b8a87858447464540444342413d3e3c3a39383736353449483f3b3231 ++
      wordBlock 8 24 0x7e7d83827c81807b7a7f797871706a6f6e6d6c6b77767569).toArray

theorem row1581_length : List.length AlphaIrreducible15Expanded.m1581.bad = 144 := by decide +kernel

theorem row1581_window0 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1581.bad alpha1betaModes.m1581.bad row1581_addresses 0 100 = true := by decide +kernel

theorem row1581_window1 : Scalars.locatedWindow AlphaIrreducible15Expanded.m1581.bad alpha1betaModes.m1581.bad row1581_addresses 100 44 = true := by decide +kernel

theorem row1581 : Scalars.Receipt GateBits.models[1]! 1581 alpha1betaModes.m1581.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible15Modes.m1581) (expanded := AlphaIrreducible15Expanded.m1581.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1581_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible15Book.complete1581
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1581_window0 row1581_window1); rw [row1581_length]; exact h))

def row1585_addresses : Array Nat := (wordBlock 7 60 0xc362bd6ab529d2a2edd3970ddb2c56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 60 0xb566edcb7365d09f3a63568cd9315ac17ae3c7ce9c284c9111218284101c1a2468501a326cc172c5470c164078d1400101cb931e2 ++
      wordBlock 7 60 0xcf1a2ca93223bf7cf5e41810e2422650911448d0a01c4078d182c51f3c74e060a242080e0cd972c68c982a04002efdba73eb82fde ++
      wordBlock 7 12 0xe5c77eee1b766bd5a7368).toArray

theorem row1585_length : List.length AlphaIrreducible16Expanded.m1585.bad = 192 := by decide +kernel

theorem row1585_window0 : Scalars.locatedWindow AlphaIrreducible16Expanded.m1585.bad alpha1betaModes.m1585.bad row1585_addresses 0 100 = true := by decide +kernel

theorem row1585_window1 : Scalars.locatedWindow AlphaIrreducible16Expanded.m1585.bad alpha1betaModes.m1585.bad row1585_addresses 100 92 = true := by decide +kernel

theorem row1585 : Scalars.Receipt GateBits.models[1]! 1585 alpha1betaModes.m1585.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1585) (expanded := AlphaIrreducible16Expanded.m1585.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1585_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible16Book.complete1585
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1585_window0 row1585_window1); rw [row1585_length]; exact h))

theorem row1587 : Scalars.Receipt GateBits.models[1]! 1587 alpha1betaModes.m1587.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1587) (expanded := AlphaIrreducible16Expanded.m1587.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 6 48 0xaa7a689a59238a07e1287209becbadad55166585d32c50c479d71b6924503ce34c182040).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible16Book.complete1587
    (by decide +kernel) (by decide +kernel)

theorem row1597 : Scalars.Receipt GateBits.models[1]! 1597 alpha1betaModes.m1597.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1597) (expanded := AlphaIrreducible16Expanded.m1597.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 6 60 0x7e079d71b8c51030810081c6b6cbee65a6175955134820402071851039e69644503ce34c2ca2481c61440c2040 ++
      wordBlock 6 6 0xaeaa68862).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible16Book.complete1597
    (by decide +kernel) (by decide +kernel)

theorem row1603 : Scalars.Receipt GateBits.models[1]! 1603 alpha1betaModes.m1603.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1603) (expanded := AlphaIrreducible16Expanded.m1603.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 5 33 0x17b56939448010719d358b51420141ee4a0e618820).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible16Book.complete1603
    (by decide +kernel) (by decide +kernel)

theorem row1605 : Scalars.Receipt GateBits.models[1]! 1605 alpha1betaModes.m1605.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1605) (expanded := AlphaIrreducible16Expanded.m1605.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 7 60 0x8e911a14480f9e3a4490f205098e10242030a0010162c17ae5ab15aa52a13a64a70d9a3260b962a50992224078a0e182840608080 ++
      wordBlock 7 48 0x7d1a1c5890613f80f5dbc74e1bb96cd19336a40793284490d16301850804002a74a8519f3a6cb992a449).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible16Book.complete1605
    (by decide +kernel) (by decide +kernel)

theorem row1624 : Scalars.Receipt GateBits.models[1]! 1624 alpha1betaModes.m1624.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1624) (expanded := AlphaIrreducible16Expanded.m1624.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible16Book.complete1624
    (by decide +kernel) (by decide +kernel)

theorem row1630 : Scalars.Receipt GateBits.models[1]! 1630 alpha1betaModes.m1630.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1630) (expanded := AlphaIrreducible16Expanded.m1630.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible16Book.complete1630
    (by decide +kernel) (by decide +kernel)

theorem row1632 : Scalars.Receipt GateBits.models[1]! 1632 alpha1betaModes.m1632.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1632) (expanded := AlphaIrreducible16Expanded.m1632.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible16Book.complete1632
    (by decide +kernel) (by decide +kernel)

theorem row1648 : Scalars.Receipt GateBits.models[1]! 1648 alpha1betaModes.m1648.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible16Modes.m1648) (expanded := AlphaIrreducible16Expanded.m1648.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible16Book.complete1648
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts29
