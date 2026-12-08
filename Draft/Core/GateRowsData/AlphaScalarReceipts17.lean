import Draft.Core.GateRowsData.ScalarOrbit1x1093Join
import Draft.Core.GateRowsData.AlphaIrreducible12Book
import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
import Draft.Core.GateRowsData.AlphaScalarPrefixes
import Draft.Core.GateRowsData.alpha1betaModesPart5
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts17

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1093 : Scalars.Receipt GateBits.models[1]! 1093 alpha1betaModes.m1093.bad :=
  ScalarOrbit1x1093.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible12Book.complete1093

end Seven.GateSheet.AlphaScalarReceipts17
