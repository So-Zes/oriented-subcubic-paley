module

public import Draft.Core.GateRowsData.ScalarOrbit3x2784Join
public import Draft.Core.GateRowsData.BetaIrreducible7Book
public import Draft.Core.GateRowsData.BetaIrreducible7Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts50

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2784 : Scalars.Receipt GateBits.models[3]! 2784 beta1betaModes.m2784.bad :=
  ScalarOrbit3x2784.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible7Book.complete2784

end Seven.GateSheet.BetaScalarReceipts50
