module

public import Draft.Core.OneOpenForkBits

@[expose] public section

/-! Fork closure for block 6 of the one-open state family. -/

namespace Seven.OneOpen

set_option maxHeartbeats 0 in
theorem forks6 : ∀ (i : Fin 100) (k : ForkKind) (y : CleanWindow.Colour),
    forkCheck (blockIndex 6 i) k y = true := by decide +kernel

end Seven.OneOpen
