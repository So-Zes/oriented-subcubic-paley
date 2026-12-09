module

public import Draft.Core.GateRowsData.ScalarOrbit3x2628Join
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts47

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2628 : Scalars.Receipt GateBits.models[3]! 2628 beta1betaModes.m2628.bad :=
  ScalarOrbit3x2628.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible3Book.complete2628

end Seven.GateSheet.BetaScalarReceipts47
