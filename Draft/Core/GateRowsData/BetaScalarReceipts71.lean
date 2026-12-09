module

public import Draft.Core.GateRowsData.ScalarOrbit3x3510Join
public import Draft.Core.GateRowsData.BetaIrreducible0Book
public import Draft.Core.GateRowsData.BetaIrreducible0Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts71

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3510 : Scalars.Receipt GateBits.models[3]! 3510 beta1betaModes.m3510.bad :=
  ScalarOrbit3x3510.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible0Book.complete3510

end Seven.GateSheet.BetaScalarReceipts71
