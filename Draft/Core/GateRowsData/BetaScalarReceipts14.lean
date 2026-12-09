module

public import Draft.Core.GateRowsData.ScalarOrbit3x1116Join
public import Draft.Core.GateRowsData.BetaIrreducible32Book
public import Draft.Core.GateRowsData.BetaIrreducible32Expanded
public import Draft.Core.GateRowsData.BetaIrreducible4Book
public import Draft.Core.GateRowsData.BetaIrreducible4Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts14

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1116 : Scalars.Receipt GateBits.models[3]! 1116 beta1betaModes.m1116.bad :=
  ScalarOrbit3x1116.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible4Book.complete1116

def row1136_addresses : Array Nat := (wordBlock 8 60 0x46c6b6a696867666564636261605f5e5d54535251504f4e4d4c4b2a292827262524232221201f1e1d1c1b1a19181716150e09080706050403020100 ++
      wordBlock 8 60 0x3027a79767572717c7b78777473706e6f6d5b5c5a594c4b4f504d4e484742413e3d4a4944464543403f3c3b18171516191a140d0c0a0b0302010005 ++
      wordBlock 8 57 0x86858c8b84838a89828188877f807e7d555658574d4e4b4c504f3334393a313237382f2e302d35362b2c15161a191718131211100f01000504).toArray

theorem row1136_length : List.length BetaIrreducible32Expanded.m1136.bad = 177 := by decide +kernel

theorem row1136_window0 : Scalars.locatedWindow BetaIrreducible32Expanded.m1136.bad beta1betaModes.m1136.bad row1136_addresses 0 100 = true := by decide +kernel

theorem row1136_window1 : Scalars.locatedWindow BetaIrreducible32Expanded.m1136.bad beta1betaModes.m1136.bad row1136_addresses 100 77 = true := by decide +kernel

theorem row1136 : Scalars.Receipt GateBits.models[3]! 1136 beta1betaModes.m1136.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible32Modes.m1136) (expanded := BetaIrreducible32Expanded.m1136.bad)
    (ids := BetaPrefixes.p33) (addresses := row1136_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible32Book.complete1136
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1136_window0 row1136_window1); rw [row1136_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts14
