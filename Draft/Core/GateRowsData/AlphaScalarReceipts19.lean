import Draft.Core.GateRowsData.ScalarOrbit1x1099Join
import Draft.Core.GateRowsData.AlphaIrreducible12Book
import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
import Draft.Core.GateRowsData.AlphaScalarPrefixes
import Draft.Core.GateRowsData.alpha1betaModesPart3
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts19

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1099 : Scalars.Receipt GateBits.models[1]! 1099 alpha1betaModes.m1099.bad :=
  ScalarOrbit1x1099.receipt (ids := AlphaPrefixes.p312)
    AlphaScalarPrefixes.p312 AlphaIrreducible12Book.complete1099

end Seven.GateSheet.AlphaScalarReceipts19
