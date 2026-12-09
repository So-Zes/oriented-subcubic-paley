module

public import Draft.Core.OneOpenForkBits

@[expose] public section

/-! Fork closure for block 2 of the one-open state family. -/

namespace Seven.OneOpen

set_option maxHeartbeats 0 in
theorem forks2 : ∀ (i : Fin 100) (k : ForkKind) (y : CleanWindow.Colour),
    forkCheck (blockIndex 2 i) k y = true := by decide +kernel

end Seven.OneOpen
