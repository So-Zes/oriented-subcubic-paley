module

public import Draft.Core.BetaMasks
public import Draft.Core.BetaOuterData

@[expose] public section

/-! Recovering the external beta relation from the checked physical path masks. -/

namespace Seven.BetaChart

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem outer_eq : ∀ r t x y a b, outerRow r t x y a b = grow r t x y a b := by decide +kernel

end Seven.BetaChart
