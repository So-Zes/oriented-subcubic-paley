module

public import Draft.Core.GateRowsData.ScalarOrbit3x1324Join
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts22

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1324 : Scalars.Receipt GateBits.models[3]! 1324 beta1betaModes.m1324.bad :=
  ScalarOrbit3x1324.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible18Book.complete1324

end Seven.GateSheet.BetaScalarReceipts22
