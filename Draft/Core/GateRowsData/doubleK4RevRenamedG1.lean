module

public import Draft.Core.GateRowsData.doubleK4RevSymmetries0

@[expose] public section

/-! # Complete G1 rows in the other eligible printed order -/

namespace Seven.GateSheet.doubleK4RevRenamedG1

open GateBits

def codes := doubleK4RevSymmetries0.codes

theorem complete : ∀ w ∈ codes, Reordered models[12]! w := by
  exact doubleK4RevSymmetries0.complete

end Seven.GateSheet.doubleK4RevRenamedG1
