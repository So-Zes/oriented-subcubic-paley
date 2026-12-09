module

public import Draft.Core.GateRowsData.ScalarOrbit3x2622Join
public import Draft.Core.GateRowsData.BetaIrreducible7Book
public import Draft.Core.GateRowsData.BetaIrreducible7Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts46

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2622 : Scalars.Receipt GateBits.models[3]! 2622 beta1betaModes.m2622.bad :=
  ScalarOrbit3x2622.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible7Book.complete2622

end Seven.GateSheet.BetaScalarReceipts46
