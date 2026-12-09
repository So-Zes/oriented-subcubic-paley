module

public import Draft.Core.GateRowsData.ScalarOrbit3x1092Join
public import Draft.Core.GateRowsData.BetaIrreducible10Book
public import Draft.Core.GateRowsData.BetaIrreducible10Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts12

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1092 : Scalars.Receipt GateBits.models[3]! 1092 beta1betaModes.m1092.bad :=
  ScalarOrbit3x1092.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible10Book.complete1092

end Seven.GateSheet.BetaScalarReceipts12
