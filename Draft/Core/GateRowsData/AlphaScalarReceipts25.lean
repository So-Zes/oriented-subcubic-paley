module

public import Draft.Core.GateRowsData.ScalarOrbit1x1327Join
public import Draft.Core.GateRowsData.AlphaIrreducible14Book
public import Draft.Core.GateRowsData.AlphaIrreducible14Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts25

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1327 : Scalars.Receipt GateBits.models[1]! 1327 alpha1betaModes.m1327.bad :=
  ScalarOrbit1x1327.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible14Book.complete1327

end Seven.GateSheet.AlphaScalarReceipts25
