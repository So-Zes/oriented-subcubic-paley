module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows4_4

def entries : Array Certificate := #[
  .intact 0,
  .intact 0]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 2, (entries[j.val]?.getD default).check keys 1213 shape4 ((rows shape4)[128+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows4_4
