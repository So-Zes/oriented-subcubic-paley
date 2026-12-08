import Draft.Core.GateRowsData.ScalarOrbit3x3510Join
import Draft.Core.GateRowsData.BetaIrreducible0Book
import Draft.Core.GateRowsData.BetaIrreducible0Expanded
import Draft.Core.GateRowsData.BetaScalarPrefixes
import Draft.Core.GateRowsData.beta1betaModesPart0
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts71

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3510 : Scalars.Receipt GateBits.models[3]! 3510 beta1betaModes.m3510.bad :=
  ScalarOrbit3x3510.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible0Book.complete3510

end Seven.GateSheet.BetaScalarReceipts71
