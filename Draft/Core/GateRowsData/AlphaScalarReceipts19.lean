module

public import Draft.Core.GateRowsData.ScalarOrbit1x1099Join
public import Draft.Core.GateRowsData.AlphaIrreducible12Book
public import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts19

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1099 : Scalars.Receipt GateBits.models[1]! 1099 alpha1betaModes.m1099.bad :=
  ScalarOrbit1x1099.receipt (ids := AlphaPrefixes.p312)
    AlphaScalarPrefixes.p312 AlphaIrreducible12Book.complete1099

end Seven.GateSheet.AlphaScalarReceipts19
