module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank2R17
public import Draft.Core.ThroughRuleBank2R20

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows2_0

def entries : Array Certificate := #[
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 1,
  .intact 0,
  .intact 1,
  .intact 3,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 1,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .contacts Pattern.M2R17.rules,
  .intact 1,
  .intact 0,
  .contacts Pattern.M2R20.rules,
  .intact 0,
  .intact 0,
  .intact 3,
  .intact 3,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape2 ((rows shape2)[0+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows2_0
