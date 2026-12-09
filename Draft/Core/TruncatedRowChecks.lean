module

public import Draft.Core.TruncatedScalar

@[expose] public section

/-! # Closure of the 324 fixed-suffix frontiers in consecutive groups of 32 -/

namespace Seven.OneOpen.Truncated

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem blocks : ∀ i : Fin 11, blockValid i = true := by decide +kernel

end Seven.OneOpen.Truncated
