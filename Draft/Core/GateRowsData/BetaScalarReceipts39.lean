module

public import Draft.Core.GateRowsData.ScalarOrbit3x2542Join
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts39

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2542 : Scalars.Receipt GateBits.models[3]! 2542 beta1betaModes.m2542.bad :=
  ScalarOrbit3x2542.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible25Book.complete2542

end Seven.GateSheet.BetaScalarReceipts39
