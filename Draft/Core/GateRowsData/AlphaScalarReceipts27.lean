import Draft.Core.GateRowsData.ScalarOrbit1x1335Join
import Draft.Core.GateRowsData.AlphaIrreducible14Book
import Draft.Core.GateRowsData.AlphaIrreducible14Expanded
import Draft.Core.GateRowsData.AlphaScalarPrefixes
import Draft.Core.GateRowsData.alpha1betaModesPart0
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts27

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1335 : Scalars.Receipt GateBits.models[1]! 1335 alpha1betaModes.m1335.bad :=
  ScalarOrbit1x1335.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible14Book.complete1335

end Seven.GateSheet.AlphaScalarReceipts27
