module

public import Draft.Core.GateRowsData.ScalarOrbit1x1333Join
public import Draft.Core.GateRowsData.AlphaIrreducible14Book
public import Draft.Core.GateRowsData.AlphaIrreducible14Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts26

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1333 : Scalars.Receipt GateBits.models[1]! 1333 alpha1betaModes.m1333.bad :=
  ScalarOrbit1x1333.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible14Book.complete1333

end Seven.GateSheet.AlphaScalarReceipts26
