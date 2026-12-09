module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank5R249
public import Draft.Core.ThroughRuleBank5R251
public import Draft.Core.ThroughRuleBank5R255

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows5_7

def entries : Array Certificate := #[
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
  .contacts Pattern.M5R249.rules,
  .intact 0,
  .contacts Pattern.M5R251.rules,
  .intact 0,
  .intact 417,
  .intact 737,
  .contacts Pattern.M5R255.rules]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape5 ((rows shape5)[224+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows5_7
