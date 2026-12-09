module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank5R145
public import Draft.Core.ThroughRuleBank5R146
public import Draft.Core.ThroughRuleBank5R147

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows5_4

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
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 359,
  .intact 0,
  .intact 359,
  .intact 0,
  .intact 359,
  .contacts Pattern.M5R145.rules,
  .contacts Pattern.M5R146.rules,
  .contacts Pattern.M5R147.rules,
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
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape5 ((rows shape5)[128+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows5_4
