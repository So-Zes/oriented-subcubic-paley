import Draft.Core.GateRowsData.ScalarOrbit1x1090Join
import Draft.Core.GateRowsData.AlphaIrreducible11Book
import Draft.Core.GateRowsData.AlphaIrreducible11Expanded
import Draft.Core.GateRowsData.AlphaScalarPrefixes
import Draft.Core.GateRowsData.alpha1betaModesPart1
import Draft.Core.GateScalarReceipt

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts14

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1090 : Scalars.Receipt GateBits.models[1]! 1090 alpha1betaModes.m1090.bad :=
  ScalarOrbit1x1090.receipt (ids := AlphaPrefixes.p31)
    AlphaScalarPrefixes.p31 AlphaIrreducible11Book.complete1090

end Seven.GateSheet.AlphaScalarReceipts14
