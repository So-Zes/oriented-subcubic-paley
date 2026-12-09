module

public import Draft.Core.GateRowsData.ScalarOrbit3x2524Join
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts36

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2524 : Scalars.Receipt GateBits.models[3]! 2524 beta1betaModes.m2524.bad :=
  ScalarOrbit3x2524.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible27Book.complete2524

end Seven.GateSheet.BetaScalarReceipts36
