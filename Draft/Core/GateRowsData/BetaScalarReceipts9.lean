module

public import Draft.Core.GateRowsData.ScalarOrbit3x1084Join
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts9

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1084 : Scalars.Receipt GateBits.models[3]! 1084 beta1betaModes.m1084.bad :=
  ScalarOrbit3x1084.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible25Book.complete1084

end Seven.GateSheet.BetaScalarReceipts9
