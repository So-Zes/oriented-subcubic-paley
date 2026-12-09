module

public import Draft.Core.GateRowsData.BetaIrreducible20Book
public import Draft.Core.GateRowsData.BetaIrreducible20Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts35

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2521 : Scalars.Receipt GateBits.models[3]! 2521 beta1betaModes.m2521.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible20Modes.m2521) (expanded := BetaIrreducible20Expanded.m2521.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 18 0xa76843b68751987620).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible20Book.complete2521
    (by decide +kernel) (by decide +kernel)

def row2523_addresses : Array Nat := (wordBlock 9 60 0x4ba58bc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94491e8f0763a1c8e06e361a8d06632188c05e2e168b0562a088401e0e06830160a048200e04018080200 ++
      wordBlock 9 60 0x3014000200bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b2992c863b198ac461ad552a853a994aa451a8942a04fa793a9c4da693298 ++
      wordBlock 9 60 0x4f269329b4ba593092482352a9449a451e8e4622d128541a2910874321104814011c90461f9108a4321104803e178c05a2c150c4642e158a44e26128a044201208c421f ++
      wordBlock 9 60 0xa86430170a04c24010000a572a94c96472e96cb251279349245218ec7237198c45e29208fc7a35168ac4da0d268b2d9ccf6633584b4592c560b3572b55eac55aa93a9c ++
      wordBlock 9 60 0x5cae16c9c4f275329b4d25930973c9fcf07e3e9f0ee7b3d1d8ea713a1c0e66f371b4e46c359a8d26833990c66230980cc652f8b05a31190ac602f150b83a1e0e06c3416 ++
      wordBlock 9 45 0x10d8642e250a88c421f098441e1d0682bf1f6fa8240e04f980c01fef87f3f5eef67abd1def3793c1e2c15f3017ebd5e2dd76ba).toArray

theorem row2523_length : List.length BetaIrreducible9Expanded.m2523.bad = 345 := by decide +kernel

theorem row2523_window0 : Scalars.locatedWindow BetaIrreducible9Expanded.m2523.bad beta1betaModes.m2523.bad row2523_addresses 0 100 = true := by decide +kernel

theorem row2523_window1 : Scalars.locatedWindow BetaIrreducible9Expanded.m2523.bad beta1betaModes.m2523.bad row2523_addresses 100 100 = true := by decide +kernel

theorem row2523_window2 : Scalars.locatedWindow BetaIrreducible9Expanded.m2523.bad beta1betaModes.m2523.bad row2523_addresses 200 87 = true := by decide +kernel

theorem row2523_window3 : Scalars.locatedWindow BetaIrreducible9Expanded.m2523.bad beta1betaModes.m2523.bad row2523_addresses 287 58 = true := by decide +kernel

theorem row2523 : Scalars.Receipt GateBits.models[3]! 2523 beta1betaModes.m2523.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible9Modes.m2523) (expanded := BetaIrreducible9Expanded.m2523.bad)
    (ids := BetaPrefixes.p33) (addresses := row2523_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible9Book.complete2523
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2523_window0 row2523_window1) row2523_window2) row2523_window3); rw [row2523_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts35
