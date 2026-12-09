module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank6R252
public import Draft.Core.ThroughRuleBank6R255

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows6_7

def entries : Array Certificate := #[
  .intact 995,
  .intact 0,
  .intact 0,
  .intact 810,
  .intact 810,
  .intact 810,
  .intact 813,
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
  .intact 813,
  .intact 811,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .contacts Pattern.M6R252.rules,
  .intact 811,
  .intact 0,
  .contacts Pattern.M6R255.rules]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape6 ((rows shape6)[224+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows6_7
