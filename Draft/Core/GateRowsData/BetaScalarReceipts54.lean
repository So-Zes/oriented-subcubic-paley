module

public import Draft.Core.GateRowsData.ScalarOrbit3x3088Join
public import Draft.Core.GateRowsData.ScalarOrbit3x3090Join
public import Draft.Core.GateRowsData.BetaIrreducible20Book
public import Draft.Core.GateRowsData.BetaIrreducible20Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts54

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3088 : Scalars.Receipt GateBits.models[3]! 3088 beta1betaModes.m3088.bad :=
  ScalarOrbit3x3088.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible20Book.complete3088

theorem row3090 : Scalars.Receipt GateBits.models[3]! 3090 beta1betaModes.m3090.bad :=
  ScalarOrbit3x3090.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible9Book.complete3090

end Seven.GateSheet.BetaScalarReceipts54
