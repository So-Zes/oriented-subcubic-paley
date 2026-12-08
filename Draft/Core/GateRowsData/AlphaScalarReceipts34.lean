import Draft.Core.GateRowsData.ScalarOrbit1x1821Join
import Draft.Core.GateRowsData.AlphaIrreducible17Book
import Draft.Core.GateRowsData.AlphaIrreducible17Expanded
import Draft.Core.GateRowsData.AlphaScalarPrefixes
import Draft.Core.GateRowsData.alpha1betaModesPart0
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts34

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1821 : Scalars.Receipt GateBits.models[1]! 1821 alpha1betaModes.m1821.bad :=
  ScalarOrbit1x1821.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible17Book.complete1821

end Seven.GateSheet.AlphaScalarReceipts34
