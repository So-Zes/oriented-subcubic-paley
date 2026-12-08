import Draft.Core.GateRowsData.prism1RevSymmetries0

/-! # Complete G1 rows in the other eligible printed order -/

namespace Seven.GateSheet.prism1RevRenamedG1

open GateBits

def codes := prism1RevSymmetries0.codes

theorem complete : ∀ w ∈ codes, Reordered models[11]! w := by
  exact prism1RevSymmetries0.complete

end Seven.GateSheet.prism1RevRenamedG1
