module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank5R209
public import Draft.Core.ThroughRuleBank5R210
public import Draft.Core.ThroughRuleBank5R211
public import Draft.Core.ThroughRuleBank5R220

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows5_6

def entries : Array Certificate := #[
  .intact 416,
  .intact 416,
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
  .intact 359,
  .intact 0,
  .intact 359,
  .intact 0,
  .intact 359,
  .contacts Pattern.M5R209.rules,
  .contacts Pattern.M5R210.rules,
  .contacts Pattern.M5R211.rules,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .contacts Pattern.M5R220.rules,
  .intact 416,
  .intact 416,
  .intact 0]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape5 ((rows shape5)[192+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows5_6
