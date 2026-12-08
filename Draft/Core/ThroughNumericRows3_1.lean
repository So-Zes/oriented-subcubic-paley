import Draft.Core.ThroughNumericData
import Draft.Core.ThroughMaskIndex
import Draft.Core.ThroughRuleBank3R33
import Draft.Core.ThroughRuleBank3R51
import Draft.Core.ThroughRuleBank3R53
import Draft.Core.ThroughRuleBank3R59

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows3_1

def entries : Array Certificate := #[
  .intact 132,
  .contacts Pattern.M3R33.rules,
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
  .contacts Pattern.M3R51.rules,
  .intact 0,
  .contacts Pattern.M3R53.rules,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .contacts Pattern.M3R59.rules,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape3 ((rows shape3)[32+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows3_1
