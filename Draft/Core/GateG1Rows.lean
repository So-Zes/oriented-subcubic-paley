module

public import Draft.Core.GateG1Codes
public import Draft.Core.GateStrategies

@[expose] public section

/-! # Physical statements of the published elementary gate rows -/

namespace Seven.GateCore
open GateTable

/-- The forward models carry the canonical words in printed edge order.
The final three tags are handled by reversal or renaming. -/
def G1Rows : Prop :=
  ∀ (j : Tag) (w : ℕ), w ∈ GateG1.codes j → (packedStencil j w).RowBank

/-- The three families used for transport admit every exterior colouring
at every listed word, independently of the exterior sign pattern. -/
def G1FullRows : Prop :=
  ∀ (j : Tag) (w : ℕ), (j=8 ∨ j=5 ∨ j=6) → w ∈ GateG1.codes j →
    Covers (packedStencil j w).kinds (packedStencil j w).rules []

end Seven.GateCore
