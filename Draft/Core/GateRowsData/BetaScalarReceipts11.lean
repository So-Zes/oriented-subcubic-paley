module

public import Draft.Core.GateRowsData.ScalarOrbit3x1090Join
public import Draft.Core.GateRowsData.BetaIrreducible21Book
public import Draft.Core.GateRowsData.BetaIrreducible21Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts11

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1090 : Scalars.Receipt GateBits.models[3]! 1090 beta1betaModes.m1090.bad :=
  ScalarOrbit3x1090.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible21Book.complete1090

end Seven.GateSheet.BetaScalarReceipts11
