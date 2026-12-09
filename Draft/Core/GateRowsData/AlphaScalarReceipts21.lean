module

public import Draft.Core.GateRowsData.ScalarOrbit1x1117Join
public import Draft.Core.GateRowsData.AlphaIrreducible12Book
public import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts21

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1117 : Scalars.Receipt GateBits.models[1]! 1117 alpha1betaModes.m1117.bad :=
  ScalarOrbit1x1117.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible12Book.complete1117

end Seven.GateSheet.AlphaScalarReceipts21
