module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows5_1

def entries : Array Certificate := #[
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 359,
  .intact 359,
  .intact 359,
  .intact 359,
  .intact 359,
  .intact 417,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 416,
  .intact 359,
  .intact 359,
  .intact 359,
  .intact 359,
  .intact 359,
  .intact 417]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape5 ((rows shape5)[32+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows5_1
