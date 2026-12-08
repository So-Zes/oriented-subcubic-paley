import Draft.Core.GateRowsData.ScalarOrbit3x1332Join
import Draft.Core.GateRowsData.BetaIrreducible3Book
import Draft.Core.GateRowsData.BetaIrreducible3Expanded
import Draft.Core.GateRowsData.BetaScalarPrefixes
import Draft.Core.GateRowsData.beta1betaModesPart0
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts24

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1332 : Scalars.Receipt GateBits.models[3]! 1332 beta1betaModes.m1332.bad :=
  ScalarOrbit3x1332.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible3Book.complete1332

end Seven.GateSheet.BetaScalarReceipts24
