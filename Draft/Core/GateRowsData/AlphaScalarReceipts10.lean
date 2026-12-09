module

public import Draft.Core.GateRowsData.AlphaIrreducible10Book
public import Draft.Core.GateRowsData.AlphaIrreducible10Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts10

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row920 : Scalars.Receipt GateBits.models[1]! 920 alpha1betaModes.m920.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m920) (expanded := AlphaIrreducible10Expanded.m920.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible10Book.complete920
    (by decide +kernel) (by decide +kernel)

theorem row922 : Scalars.Receipt GateBits.models[1]! 922 alpha1betaModes.m922.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m922) (expanded := AlphaIrreducible10Expanded.m922.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible10Book.complete922
    (by decide +kernel) (by decide +kernel)

theorem row924 : Scalars.Receipt GateBits.models[1]! 924 alpha1betaModes.m924.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m924) (expanded := AlphaIrreducible10Expanded.m924.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible10Book.complete924
    (by decide +kernel) (by decide +kernel)

theorem row928 : Scalars.Receipt GateBits.models[1]! 928 alpha1betaModes.m928.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m928) (expanded := AlphaIrreducible10Expanded.m928.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible10Book.complete928
    (by decide +kernel) (by decide +kernel)

theorem row930 : Scalars.Receipt GateBits.models[1]! 930 alpha1betaModes.m930.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m930) (expanded := AlphaIrreducible10Expanded.m930.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible10Book.complete930
    (by decide +kernel) (by decide +kernel)

theorem row936 : Scalars.Receipt GateBits.models[1]! 936 alpha1betaModes.m936.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m936) (expanded := AlphaIrreducible10Expanded.m936.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible10Book.complete936
    (by decide +kernel) (by decide +kernel)

theorem row946 : Scalars.Receipt GateBits.models[1]! 946 alpha1betaModes.m946.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m946) (expanded := AlphaIrreducible10Expanded.m946.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible10Book.complete946
    (by decide +kernel) (by decide +kernel)

theorem row948 : Scalars.Receipt GateBits.models[1]! 948 alpha1betaModes.m948.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m948) (expanded := AlphaIrreducible10Expanded.m948.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible10Book.complete948
    (by decide +kernel) (by decide +kernel)

theorem row954 : Scalars.Receipt GateBits.models[1]! 954 alpha1betaModes.m954.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m954) (expanded := AlphaIrreducible10Expanded.m954.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible10Book.complete954
    (by decide +kernel) (by decide +kernel)

def row1061_addresses : Array Nat := (wordBlock 8 60 0x1b1c1a1918080b0a09706f6e6d6c6b6a696867666564636257565554535251504f4e4b2c2b2a29282726252417161514131211100f0e0d0c03020100 ++
      wordBlock 8 60 0x3e3d323136303534332f2e38372d06050407979893928f96959491908e8d8c8b8a61585b5a595f5d605e5c4c46454443494a484742221d23211e201f ++
      wordBlock 8 33 0x84897f7e7d8382817c807b888786857574737271787a7977764d3c3b3a39413f40).toArray

theorem row1061_length : List.length AlphaIrreducible10Expanded.m1061.bad = 153 := by decide +kernel

theorem row1061_window0 : Scalars.locatedWindow AlphaIrreducible10Expanded.m1061.bad alpha1betaModes.m1061.bad row1061_addresses 0 100 = true := by decide +kernel

theorem row1061_window1 : Scalars.locatedWindow AlphaIrreducible10Expanded.m1061.bad alpha1betaModes.m1061.bad row1061_addresses 100 53 = true := by decide +kernel

theorem row1061 : Scalars.Receipt GateBits.models[1]! 1061 alpha1betaModes.m1061.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible10Modes.m1061) (expanded := AlphaIrreducible10Expanded.m1061.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1061_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible10Book.complete1061
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1061_window0 row1061_window1); rw [row1061_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts10
