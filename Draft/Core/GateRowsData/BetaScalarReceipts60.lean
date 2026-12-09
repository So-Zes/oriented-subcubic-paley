module

public import Draft.Core.GateRowsData.ScalarOrbit3x3244Join
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts60

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3244 : Scalars.Receipt GateBits.models[3]! 3244 beta1betaModes.m3244.bad :=
  ScalarOrbit3x3244.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible24Book.complete3244

end Seven.GateSheet.BetaScalarReceipts60
