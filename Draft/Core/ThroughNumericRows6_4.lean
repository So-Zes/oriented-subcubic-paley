module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank6R131
public import Draft.Core.ThroughRuleBank6R148

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows6_4

def entries : Array Certificate := #[
  .intact 4,
  .intact 811,
  .intact 0,
  .contacts Pattern.M6R131.rules,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 810,
  .intact 811,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 810,
  .intact 0,
  .contacts Pattern.M6R148.rules,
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
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape6 ((rows shape6)[128+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows6_4
