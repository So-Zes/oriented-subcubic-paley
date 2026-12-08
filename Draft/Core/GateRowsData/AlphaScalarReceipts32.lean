import Draft.Core.GateRowsData.ScalarOrbit1x1813Join
import Draft.Core.GateRowsData.AlphaIrreducible17Book
import Draft.Core.GateRowsData.AlphaIrreducible17Expanded
import Draft.Core.GateRowsData.AlphaScalarPrefixes
import Draft.Core.GateRowsData.alpha1betaModesPart4
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts32

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1813 : Scalars.Receipt GateBits.models[1]! 1813 alpha1betaModes.m1813.bad :=
  ScalarOrbit1x1813.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible17Book.complete1813

end Seven.GateSheet.AlphaScalarReceipts32
