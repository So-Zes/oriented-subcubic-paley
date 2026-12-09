module

public import Draft.Core.GateRowsData.ScalarOrbit1x1093Join
public import Draft.Core.GateRowsData.AlphaIrreducible12Book
public import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts17

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1093 : Scalars.Receipt GateBits.models[1]! 1093 alpha1betaModes.m1093.bad :=
  ScalarOrbit1x1093.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible12Book.complete1093

end Seven.GateSheet.AlphaScalarReceipts17
