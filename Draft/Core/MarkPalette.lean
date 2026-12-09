module

public import Draft.Core.WordColours

@[expose] public section

/-!
# The five labels offered by a mark

A reverse arc at a smooth arm allows two labels on the arm. In either
direction at the uncoloured vertex those two labels exclude just two of
the seven labels. Up to three such independent marks have a common choice.
-/

namespace Seven

theorem choose_mark_labels {V : Type*} [DecidableEq V] (U : Finset V) (few : U.card ≤ 3)
    (q r : V → Fin 7) (s : V → Bool) (marked : ∀ i ∈ U, paley (r i) (q i)) :
    ∃ c : Fin 7, ∀ i ∈ U, ∃ a, paley (q i) a ∧ paley a (r i) ∧ incident (s i) a c := by
  classical
  let banned (i : V) := (PathWord.mark (q i) (r i) (s i))ᶜ
  have cost : ∀ i ∈ U, (banned i).card = 2 := fun i hi => by
    simp [banned, Finset.card_compl, PathWord.mark_card _ (marked i hi)]
  have bound : (U.biUnion banned).card ≤ U.card * 2 := by
    calc
      _ ≤ ∑ i ∈ U, (banned i).card := Finset.card_biUnion_le
      _ = ∑ _i ∈ U, 2 := Finset.sum_congr rfl cost
      _ = _ := by simp
  have incomplete : U.biUnion banned ≠ Finset.univ := by
    intro full
    rw [full] at bound
    simp only [Finset.card_univ, Fintype.card_fin] at bound
    omega
  have some_free : ∃ c, c ∉ U.biUnion banned := by
    by_contra! full
    exact incomplete (Finset.eq_univ_iff_forall.2 full)
  obtain ⟨c, hc⟩ := some_free
  refine ⟨c, fun i hi => ?_⟩
  have free : c ∉ banned i := fun h => hc (Finset.mem_biUnion.2 ⟨i,hi,h⟩)
  simpa [banned] using free

end Seven
