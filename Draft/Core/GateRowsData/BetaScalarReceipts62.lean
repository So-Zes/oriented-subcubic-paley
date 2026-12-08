import Draft.Core.GateRowsData.ScalarOrbit3x3250Join
import Draft.Core.GateRowsData.BetaIrreducible20Book
import Draft.Core.GateRowsData.BetaIrreducible20Expanded
import Draft.Core.GateRowsData.BetaScalarPrefixes
import Draft.Core.GateRowsData.beta1betaModesPart2
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts62

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3250 : Scalars.Receipt GateBits.models[3]! 3250 beta1betaModes.m3250.bad :=
  ScalarOrbit3x3250.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible20Book.complete3250

end Seven.GateSheet.BetaScalarReceipts62
