module

public import Draft.Core.GateRowsData.AlphaIrreducible2Book
public import Draft.Core.GateRowsData.AlphaIrreducible2Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts2

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row373 : Scalars.Receipt GateBits.models[1]! 373 alpha1betaModes.m373.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m373) (expanded := AlphaIrreducible2Expanded.m373.bad)
    (ids := AlphaPrefixes.p311) (addresses := (wordBlock 7 60 0x9b323458f121b66ad19af64c582548991214680f9e14245880e1a4c88f1a2b86eb96ac56a94a84e992a4224078e1a302840608080 ++
      wordBlock 7 30 0x25ca8b1e3418501fbe7af1db974913253a70d9a3260b152e50992).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p311 AlphaIrreducible2Book.complete373
    (by decide +kernel) (by decide +kernel)

theorem row375 : Scalars.Receipt GateBits.models[1]! 375 alpha1betaModes.m375.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m375) (expanded := AlphaIrreducible2Expanded.m375.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 4 12 0x76459ba83210).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible2Book.complete375
    (by decide +kernel) (by decide +kernel)

theorem row383 : Scalars.Receipt GateBits.models[1]! 383 alpha1betaModes.m383.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m383) (expanded := AlphaIrreducible2Expanded.m383.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 2 3 0x24).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible2Book.complete383
    (by decide +kernel) (by decide +kernel)

theorem row385 : Scalars.Receipt GateBits.models[1]! 385 alpha1betaModes.m385.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m385) (expanded := AlphaIrreducible2Expanded.m385.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 3 12 0x7628e9b18).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible2Book.complete385
    (by decide +kernel) (by decide +kernel)

theorem row389 : Scalars.Receipt GateBits.models[1]! 389 alpha1betaModes.m389.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m389) (expanded := AlphaIrreducible2Expanded.m389.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 3 6 0x23a50).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible2Book.complete389
    (by decide +kernel) (by decide +kernel)

def row391_addresses : Array Nat := (wordBlock 8 60 0x69c9594937877767574737271706f6e69686766636261605f5e5d5c5b5a232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09020100 ++
      wordBlock 8 60 0x4039d9b9a9991908f8e8d8c8a8b9289886d6c6a6b655c5b5a6261605f5e5d3d3c3e3b3a3938353736343332312e302f2d2c2b2a2829262725240807 ++
      wordBlock 8 57 0x9e98979681807f7e8786848583827d7c7b7a79645f5e5d5c5b5a62616058575955564f53525154504e4c4d484b4a47464945444342413f4005).toArray

theorem row391_length : List.length AlphaIrreducible2Expanded.m391.bad = 177 := by decide +kernel

theorem row391_window0 : Scalars.locatedWindow AlphaIrreducible2Expanded.m391.bad alpha1betaModes.m391.bad row391_addresses 0 100 = true := by decide +kernel

theorem row391_window1 : Scalars.locatedWindow AlphaIrreducible2Expanded.m391.bad alpha1betaModes.m391.bad row391_addresses 100 77 = true := by decide +kernel

theorem row391 : Scalars.Receipt GateBits.models[1]! 391 alpha1betaModes.m391.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m391) (expanded := AlphaIrreducible2Expanded.m391.bad)
    (ids := AlphaPrefixes.p311) (addresses := row391_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p311 AlphaIrreducible2Book.complete391
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row391_window0 row391_window1); rw [row391_length]; exact h))

theorem row393 : Scalars.Receipt GateBits.models[1]! 393 alpha1betaModes.m393.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m393) (expanded := AlphaIrreducible2Expanded.m393.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 7 60 0x62c99af4c950234484fa484e9cb88f0e345890603b7cf5fbc6e3440b142438c3c74e1b3464c172c54a13244480f1c182840608080 ++
      wordBlock 7 12 0x6cb96ac56a15294ed1ab0).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible2Book.complete393
    (by decide +kernel) (by decide +kernel)

theorem row397 : Scalars.Receipt GateBits.models[1]! 397 alpha1betaModes.m397.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m397) (expanded := AlphaIrreducible2Expanded.m397.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 4 15 0xa9872edbc165430).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible2Book.complete397
    (by decide +kernel) (by decide +kernel)

theorem row399 : Scalars.Receipt GateBits.models[1]! 399 alpha1betaModes.m399.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m399) (expanded := AlphaIrreducible2Expanded.m399.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 6 60 0x8e26165d550d1c628b20904010508382169975c6ce2091872ca0830011447de4d24503cc2ca2481c61440c2040).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible2Book.complete399
    (by decide +kernel) (by decide +kernel)

theorem row410 : Scalars.Receipt GateBits.models[1]! 410 alpha1betaModes.m410.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible2Modes.m410) (expanded := AlphaIrreducible2Expanded.m410.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible2Book.complete410
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts2
