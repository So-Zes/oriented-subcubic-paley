module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows6_1

def entries : Array Certificate := #[
  .intact 0,
  .intact 0,
  .intact 4,
  .intact 0,
  .intact 4,
  .intact 0,
  .intact 4,
  .intact 4,
  .intact 811,
  .intact 810,
  .intact 810,
  .intact 810,
  .intact 811,
  .intact 0,
  .intact 810,
  .intact 0,
  .intact 0,
  .intact 4,
  .intact 4,
  .intact 0,
  .intact 0,
  .intact 4,
  .intact 4,
  .intact 812,
  .intact 4,
  .intact 813,
  .intact 810,
  .intact 810,
  .intact 810,
  .intact 812,
  .intact 810,
  .intact 0]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape6 ((rows shape6)[32+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows6_1
