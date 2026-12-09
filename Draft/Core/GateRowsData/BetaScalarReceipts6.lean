module

public import Draft.Core.GateRowsData.ScalarOrbit3x1066Join
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts6

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1066 : Scalars.Receipt GateBits.models[3]! 1066 beta1betaModes.m1066.bad :=
  ScalarOrbit3x1066.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible27Book.complete1066

end Seven.GateSheet.BetaScalarReceipts6
