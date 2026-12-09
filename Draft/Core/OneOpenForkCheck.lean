module

public import Draft.Core.OneOpenForkBits
public import Draft.Lemmas.L02_Paley

@[expose] public section

/-! Interpret a successful physical fork check at the actual off-route neighbour. -/

namespace Seven.OneOpen

open CleanWindow

theorem fork_sound {i j : Index} {k : ForkKind} {y : Colour} (h : forkCheck i k y = true)
    (ready : previous (record i) = false) (type : side (record j) = other k (side (record i)))
    (unpinned : previous (record j) = false) : ∃ x a b, incident (side (record i)) y x ∧
      bit (rowAt (record i) a) x = true ∧ linked k a b = true ∧ bit (rowAt (record j) b) (coord k x) = true := by
  obtain ⟨x,a,b,hx,rest⟩ := fork_bits h ready type unpinned
  have physical : ∀ (s : Bool) (port site : Colour), bit (neighbourhood s port) site = true → incident s port site := by
    unfold incident paley
    decide +kernel
  exact ⟨x,a,b,physical _ _ _ hx,rest⟩

end Seven.OneOpen
