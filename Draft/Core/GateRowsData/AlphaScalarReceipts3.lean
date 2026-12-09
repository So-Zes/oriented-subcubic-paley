module

public import Draft.Core.GateRowsData.AlphaIrreducible3Book
public import Draft.Core.GateRowsData.AlphaIrreducible3Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts3

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row412 : Scalars.Receipt GateBits.models[1]! 412 alpha1betaModes.m412.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m412) (expanded := AlphaIrreducible3Expanded.m412.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible3Book.complete412
    (by decide +kernel) (by decide +kernel)

theorem row416 : Scalars.Receipt GateBits.models[1]! 416 alpha1betaModes.m416.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m416) (expanded := AlphaIrreducible3Expanded.m416.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible3Book.complete416
    (by decide +kernel) (by decide +kernel)

theorem row418 : Scalars.Receipt GateBits.models[1]! 418 alpha1betaModes.m418.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m418) (expanded := AlphaIrreducible3Expanded.m418.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible3Book.complete418
    (by decide +kernel) (by decide +kernel)

theorem row420 : Scalars.Receipt GateBits.models[1]! 420 alpha1betaModes.m420.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m420) (expanded := AlphaIrreducible3Expanded.m420.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible3Book.complete420
    (by decide +kernel) (by decide +kernel)

theorem row424 : Scalars.Receipt GateBits.models[1]! 424 alpha1betaModes.m424.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m424) (expanded := AlphaIrreducible3Expanded.m424.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible3Book.complete424
    (by decide +kernel) (by decide +kernel)

theorem row426 : Scalars.Receipt GateBits.models[1]! 426 alpha1betaModes.m426.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m426) (expanded := AlphaIrreducible3Expanded.m426.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible3Book.complete426
    (by decide +kernel) (by decide +kernel)

theorem row434 : Scalars.Receipt GateBits.models[1]! 434 alpha1betaModes.m434.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m434) (expanded := AlphaIrreducible3Expanded.m434.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible3Book.complete434
    (by decide +kernel) (by decide +kernel)

theorem row436 : Scalars.Receipt GateBits.models[1]! 436 alpha1betaModes.m436.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m436) (expanded := AlphaIrreducible3Expanded.m436.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible3Book.complete436
    (by decide +kernel) (by decide +kernel)

theorem row438 : Scalars.Receipt GateBits.models[1]! 438 alpha1betaModes.m438.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m438) (expanded := AlphaIrreducible3Expanded.m438.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible3Book.complete438
    (by decide +kernel) (by decide +kernel)

theorem row442 : Scalars.Receipt GateBits.models[1]! 442 alpha1betaModes.m442.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible3Modes.m442) (expanded := AlphaIrreducible3Expanded.m442.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible3Book.complete442
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts3
