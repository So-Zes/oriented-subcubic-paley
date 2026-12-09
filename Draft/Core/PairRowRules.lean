module

public import Draft.Core.PairRowIndices
public import Draft.Core.OpenRowRules

@[expose] public section

/-! # The seed, transition and closing conditions for two open arms -/

namespace Seven.TwoOpen

open CleanWindow

class Tables (scalarRows : outParam (OneOpen.State → ℕ)) where
  code {g : Family} (i : Index g) : ℕ
  b_seed {g : Family} (b : isE g = false) (t : Bool) :
    ∃ i : Index g, check (code i) t false (bStart (origin g) t) = true
  e_seed {g : Family} (e : isE g = true) (i : OneOpen.State) (atSite : OneOpen.side (scalarRows i) = false)
    (free : OneOpen.previous (scalarRows i) = false) :
    ∃ j : Index g, check (code j) true false (eStart (scalarRows i) g) = true
  b_step {g : Family} (b : isE g = false) (i : Index g) (l : OneOpen.Letter)
    (allowed : previous (code i) = false ∨ OneOpen.pinned l = false) :
    ∃ j : Index g, check (code j) (!(side (code i))) (OneOpen.pinned l) (stepRows g (code i) l) = true
  e_step {g : Family} (e : isE g = true) (i : Index g) (x : Colour) :
    ∃ j : Index g, check (code j) (!(side (code i))) false (stepRows g (code i) ⟨x.val,by omega⟩) = true
  b_one {g : Family} (b : isE g = false) (i : Index g) (atSite : side (code i) = false) (k : Fin 6) :
    ∃ j : OneOpen.State, OneOpen.check (scalarRows j) true false (oneEnds (code i) (origin g) (fromFirst k)
      ((if fromFirst k then 0 else origin g)+delta (third k))) = true
  b_both {g : Family} (b : isE g = false) (i : Index g) (p : Pair) :
    ∃ x : Colour, bit (bothEnds (code i) (origin g) (delta (first p)) (origin g+delta (second p))) x = true
  e_last {g : Family} (e : isE g = true) (i : Index g) (atSite : side (code i) = false) (q : OneOpen.Slot) :
    ∃ x : Colour, bit (eEnds (code i) (origin g) (origin g+OneOpen.arm q)) x = true

end Seven.TwoOpen
