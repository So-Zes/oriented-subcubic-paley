import Draft.Core.GateRowsData.ScalarOrbit3x3258Join
import Draft.Core.GateRowsData.BetaIrreducible4Book
import Draft.Core.GateRowsData.BetaIrreducible4Expanded
import Draft.Core.GateRowsData.BetaScalarPrefixes
import Draft.Core.GateRowsData.beta1betaModesPart0
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts64

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3258 : Scalars.Receipt GateBits.models[3]! 3258 beta1betaModes.m3258.bad :=
  ScalarOrbit3x3258.receipt (ids := BetaPrefixes.p332)
    BetaScalarPrefixes.p332 BetaIrreducible4Book.complete3258

end Seven.GateSheet.BetaScalarReceipts64
