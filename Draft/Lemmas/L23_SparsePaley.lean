module

public import Draft.Lemmas.L21_SparseContract
public import Draft.Lemmas.L22_SparsePrimitive

@[expose] public section

namespace Seven

/-- Every subcubic orientation with 2|E(S)| ≤ 3(|S|−1) on nonempty sets maps to Paley. -/
theorem sparse_paley {V : Type*} [DecidableEq V] (G : SparseInstance V) : G.Maps := by
  classical
  suffices all : ∀ s : Finset V, ∀ H : SparseInstance V, H.vertices = s → H.Maps from
    all _ G rfl
  intro s
  refine s.strongInductionOn ?_
  intro s ih H hv
  have smaller : H.SmallerMaps := fun K hs => ih _ (hv ▸ hs) K rfl
  by_cases h : ∃ t : Finset V, t ⊂ H.vertices ∧ 2 ≤ t.card ∧ cutDeficit H.arcs t = 3
  · obtain ⟨t, ht, card, tight⟩ := h
    exact sparse_contract H smaller t ht card tight
  · apply sparse_primitive H smaller
    intro t ht tight
    by_contra! hcard
    exact h ⟨t, ht, hcard, tight⟩

end Seven
