module

public import Draft.Core.GateRowsData.ScalarOrbit3x3258Join
public import Draft.Core.GateRowsData.BetaIrreducible4Book
public import Draft.Core.GateRowsData.BetaIrreducible4Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts64

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3258 : Scalars.Receipt GateBits.models[3]! 3258 beta1betaModes.m3258.bad :=
  ScalarOrbit3x3258.receipt (ids := BetaPrefixes.p332)
    BetaScalarPrefixes.p332 BetaIrreducible4Book.complete3258

end Seven.GateSheet.BetaScalarReceipts64
