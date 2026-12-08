import Draft.Core.GateRowsData.ScalarOrbit3x3252Join
import Draft.Core.GateRowsData.BetaIrreducible9Book
import Draft.Core.GateRowsData.BetaIrreducible9Expanded
import Draft.Core.GateRowsData.BetaScalarPrefixes
import Draft.Core.GateRowsData.beta1betaModesPart1
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts63

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3252 : Scalars.Receipt GateBits.models[3]! 3252 beta1betaModes.m3252.bad :=
  ScalarOrbit3x3252.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible9Book.complete3252

end Seven.GateSheet.BetaScalarReceipts63
