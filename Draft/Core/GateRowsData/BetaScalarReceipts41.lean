module

public import Draft.Core.GateRowsData.ScalarOrbit3x2550Join
public import Draft.Core.GateRowsData.BetaIrreducible10Book
public import Draft.Core.GateRowsData.BetaIrreducible10Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts41

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2550 : Scalars.Receipt GateBits.models[3]! 2550 beta1betaModes.m2550.bad :=
  ScalarOrbit3x2550.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible10Book.complete2550

end Seven.GateSheet.BetaScalarReceipts41
