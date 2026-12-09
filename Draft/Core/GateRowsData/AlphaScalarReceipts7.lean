module

public import Draft.Core.GateRowsData.AlphaIrreducible7Book
public import Draft.Core.GateRowsData.AlphaIrreducible7Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts7

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row780 : Scalars.Receipt GateBits.models[1]! 780 alpha1betaModes.m780.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m780) (expanded := AlphaIrreducible7Expanded.m780.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible7Book.complete780
    (by decide +kernel) (by decide +kernel)

theorem row788 : Scalars.Receipt GateBits.models[1]! 788 alpha1betaModes.m788.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m788) (expanded := AlphaIrreducible7Expanded.m788.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible7Book.complete788
    (by decide +kernel) (by decide +kernel)

theorem row794 : Scalars.Receipt GateBits.models[1]! 794 alpha1betaModes.m794.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m794) (expanded := AlphaIrreducible7Expanded.m794.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible7Book.complete794
    (by decide +kernel) (by decide +kernel)

theorem row796 : Scalars.Receipt GateBits.models[1]! 796 alpha1betaModes.m796.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m796) (expanded := AlphaIrreducible7Expanded.m796.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible7Book.complete796
    (by decide +kernel) (by decide +kernel)

theorem row802 : Scalars.Receipt GateBits.models[1]! 802 alpha1betaModes.m802.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m802) (expanded := AlphaIrreducible7Expanded.m802.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible7Book.complete802
    (by decide +kernel) (by decide +kernel)

theorem row804 : Scalars.Receipt GateBits.models[1]! 804 alpha1betaModes.m804.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m804) (expanded := AlphaIrreducible7Expanded.m804.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible7Book.complete804
    (by decide +kernel) (by decide +kernel)

theorem row827 : Scalars.Receipt GateBits.models[1]! 827 alpha1betaModes.m827.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m827) (expanded := AlphaIrreducible7Expanded.m827.bad)
    (ids := AlphaPrefixes.p32) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible7Book.complete827
    (by decide +kernel) (by decide +kernel)

theorem row833 : Scalars.Receipt GateBits.models[1]! 833 alpha1betaModes.m833.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m833) (expanded := AlphaIrreducible7Expanded.m833.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 3 6 0x22a58).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible7Book.complete833
    (by decide +kernel) (by decide +kernel)

theorem row835 : Scalars.Receipt GateBits.models[1]! 835 alpha1betaModes.m835.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m835) (expanded := AlphaIrreducible7Expanded.m835.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible7Book.complete835
    (by decide +kernel) (by decide +kernel)

theorem row845 : Scalars.Receipt GateBits.models[1]! 845 alpha1betaModes.m845.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible7Modes.m845) (expanded := AlphaIrreducible7Expanded.m845.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 2 3 0x24).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible7Book.complete845
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts7
