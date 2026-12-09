module

public import Draft.Core.GateRowsData.ScalarOrbit3x3178Join
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts57

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3178 : Scalars.Receipt GateBits.models[3]! 3178 beta1betaModes.m3178.bad :=
  ScalarOrbit3x3178.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible22Book.complete3178

end Seven.GateSheet.BetaScalarReceipts57
