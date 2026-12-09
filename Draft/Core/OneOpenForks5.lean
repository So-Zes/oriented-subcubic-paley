module

public import Draft.Core.OneOpenForkBits

@[expose] public section

/-! Fork closure for block 5 of the one-open state family. -/

namespace Seven.OneOpen

set_option maxHeartbeats 0 in
theorem forks5 : ∀ (i : Fin 100) (k : ForkKind) (y : CleanWindow.Colour),
    forkCheck (blockIndex 5 i) k y = true := by decide +kernel

end Seven.OneOpen
