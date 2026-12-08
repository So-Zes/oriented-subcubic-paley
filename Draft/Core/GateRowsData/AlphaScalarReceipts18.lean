import Draft.Core.GateRowsData.ScalarOrbit1x1095Join
import Draft.Core.GateRowsData.AlphaIrreducible12Book
import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
import Draft.Core.GateRowsData.AlphaScalarPrefixes
import Draft.Core.GateRowsData.alpha1betaModesPart1
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts18

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1095 : Scalars.Receipt GateBits.models[1]! 1095 alpha1betaModes.m1095.bad :=
  ScalarOrbit1x1095.receipt (ids := AlphaPrefixes.p32)
    AlphaScalarPrefixes.p32 AlphaIrreducible12Book.complete1095

end Seven.GateSheet.AlphaScalarReceipts18
