module

public import Draft.Core.GateRowsData.ScalarOrbit3x1164Join
public import Draft.Core.GateRowsData.BetaIrreducible7Book
public import Draft.Core.GateRowsData.BetaIrreducible7Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts17

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1164 : Scalars.Receipt GateBits.models[3]! 1164 beta1betaModes.m1164.bad :=
  ScalarOrbit3x1164.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible7Book.complete1164

end Seven.GateSheet.BetaScalarReceipts17
