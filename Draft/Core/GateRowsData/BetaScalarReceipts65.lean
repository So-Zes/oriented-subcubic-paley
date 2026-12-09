module

public import Draft.Core.GateRowsData.ScalarOrbit3x3268Join
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts65

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3268 : Scalars.Receipt GateBits.models[3]! 3268 beta1betaModes.m3268.bad :=
  ScalarOrbit3x3268.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible18Book.complete3268

end Seven.GateSheet.BetaScalarReceipts65
