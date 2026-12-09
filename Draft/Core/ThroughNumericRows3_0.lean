module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank3R28

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows3_0

def entries : Array Certificate := #[
  .intact 3,
  .intact 3,
  .intact 3,
  .intact 3,
  .intact 5,
  .intact 131,
  .intact 3,
  .intact 5,
  .intact 7,
  .intact 0,
  .intact 3,
  .intact 3,
  .intact 0,
  .intact 5,
  .intact 0,
  .intact 7,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 3,
  .intact 3,
  .intact 0,
  .intact 131,
  .intact 131,
  .intact 0,
  .intact 5,
  .intact 132,
  .intact 0,
  .contacts Pattern.M3R28.rules,
  .intact 0,
  .intact 7,
  .intact 0]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape3 ((rows shape3)[0+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows3_0
