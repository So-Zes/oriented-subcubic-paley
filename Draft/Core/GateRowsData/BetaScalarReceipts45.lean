module

public import Draft.Core.GateRowsData.ScalarOrbit3x2620Join
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts45

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2620 : Scalars.Receipt GateBits.models[3]! 2620 beta1betaModes.m2620.bad :=
  ScalarOrbit3x2620.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible18Book.complete2620

end Seven.GateSheet.BetaScalarReceipts45
