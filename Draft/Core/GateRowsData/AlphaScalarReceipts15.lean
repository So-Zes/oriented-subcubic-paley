module

public import Draft.Core.GateRowsData.ScalarOrbit1x1091Join
public import Draft.Core.GateRowsData.AlphaIrreducible11Book
public import Draft.Core.GateRowsData.AlphaIrreducible11Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts15

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1091 : Scalars.Receipt GateBits.models[1]! 1091 alpha1betaModes.m1091.bad :=
  ScalarOrbit1x1091.receipt (ids := AlphaPrefixes.p32)
    AlphaScalarPrefixes.p32 AlphaIrreducible11Book.complete1091

end Seven.GateSheet.AlphaScalarReceipts15
