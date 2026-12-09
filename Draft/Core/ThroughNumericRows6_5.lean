module

public import Draft.Core.ThroughNumericData
public import Draft.Core.ThroughMaskIndex
public import Draft.Core.ThroughRuleBank6R179
public import Draft.Core.ThroughRuleBank6R191

@[expose] public section

/-! Certified physical routes for one group of removed matchings. -/

namespace Seven.Through.Frame.Numeric.Rows6_5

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
  .intact 0,
  .intact 0,
  .intact 4,
  .intact 0,
  .intact 0,
  .intact 4,
  .intact 812,
  .contacts Pattern.M6R179.rules,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 4,
  .intact 0,
  .intact 0,
  .intact 0,
  .intact 4,
  .intact 4,
  .intact 995,
  .contacts Pattern.M6R191.rules]

set_option maxRecDepth 30000 in
set_option exponentiation.threshold 1024 in
theorem checked : ∀ j : Fin 32, (entries[j.val]?.getD default).check keys 1213 shape6 ((rows shape6)[160+j.val]?.getD []) = true := by
  decide +kernel

end Seven.Through.Frame.Numeric.Rows6_5
