module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank3R73

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows3_2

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
  .contacts Pattern.M3R73.rules,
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
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 29, (entries[j.val]?.getD default).check keys 1213 shape3 ((rows shape3)[64+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows3_2
