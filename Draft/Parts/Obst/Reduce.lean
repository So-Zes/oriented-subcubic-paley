module

public import Draft.Parts.Obst.MixedC
public import Draft.Parts.Tables.OrderEight

@[expose] public section

/-!
# Theorem S from two steps

A counterexample of least order, and among those with fewest arcs, is a `Least` graph. Its vertices have
degree two or three.

* `Least.mixed_obs`: if some vertex has degree two, the cubic graph with inequalities `del A (twos A) ∪ pairs A`
  has smaller order and no map, so it contains a member of the list.
* `Least.cubic`: if no vertex has degree two, A is cubic and every nontrivial cut has at least three arcs.
  If A is moreover cyclically four-edge-connected of order at least eight, the core statement and the table of
  order eight give a map or a member of the list.

The two remaining steps are the propositions `MixedStep` and `CubicStep`; `obstruction_theorem_of` derives
Theorem S from them.
-/
namespace Seven.Obst
open Seven

/-- vertices of degree two: a member of the list in the cubic graph with inequalities gives a contradiction -/
def MixedStep : Prop := ∀ A : Finset (ℕ × ℕ), Least A → (twos A).Nonempty →
  ∀ S ⊆ del A (twos A) ∪ pairs A, Obstruction S → False

/-- cubic least graphs that are not cyclically four-edge-connected of order at least eight do not exist -/
def CubicStep : Prop := ∀ A : Finset (ℕ × ℕ), Least A → twos A = ∅ → (C4C A → (supp A).card < 8) → False

theorem exists_least_sub {α : Type*} [DecidableEq α] (P : Finset α → Prop) (A : Finset α) (h : P A) :
    ∃ B ⊆ A, P B ∧ ∀ C ⊆ B, C ≠ B → ¬ P C := by
  revert h
  induction A using Finset.strongInduction with
  | H A ih =>
    intro h
    by_cases k : ∀ C ⊆ A, C ≠ A → ¬ P C
    · exact ⟨A, subset_rfl, h, k⟩
    · push Not at k
      obtain ⟨C, hC, ne, pC⟩ := k
      obtain ⟨B, hB, pB, mB⟩ := ih C (Finset.ssubset_iff_subset_ne.2 ⟨hC, ne⟩) pC
      exact ⟨B, hB.trans hC, pB, mB⟩

variable {A : Finset (ℕ × ℕ)}

theorem Least.mixed_obs (L : Least A) (h : (twos A).Nonempty) :
    ∃ S ⊆ del A (twos A) ∪ pairs A, Obstruction S := by
  by_contra k
  push Not at k
  apply L.not_mix
  have M := L.mixMin
  have card : (supp (del A (twos A) ∪ pairs A)).card < (supp A).card := by
    have := L.card_mixed
    have : 0 < (pairs A).card := by rw [L.card_pairs]; exact h.card_pos
    omega
  have sub : Subcubic (del A (twos A) ∪ pairs A) := by
    intro v
    by_cases hv : v ∈ supp (del A (twos A) ∪ pairs A)
    · rw [M.cubic v hv]
    · rw [deg_eq_zero.2 hv]; omega
  obtain ⟨f, hf⟩ := L.ih _ M.ori sub card k
  exact ⟨f, hf.mono Finset.subset_union_left,
    fun e he => hf.ne (Or.inl (Finset.mem_union_right _ he))⟩

theorem del_empty (B : Finset (ℕ × ℕ)) : del B ∅ = B := by
  ext e; simp

theorem mixed_eq (h : twos A = ∅) : del A (twos A) ∪ pairs A = A := by
  rw [pairs, h, Finset.image_empty, Finset.union_empty, del_empty]

theorem Least.cubic (L : Least A) (h : twos A = ∅) : ∀ v ∈ supp A, deg A v = 3 := by
  have := L.mixMin.cubic; rwa [mixed_eq h] at this

theorem Least.three (L : Least A) (h : twos A = ∅) :
    ∀ X ⊆ supp A, X.Nonempty → X ≠ supp A → 3 ≤ (cut A X).card := by
  have := L.mixMin.three; rwa [mixed_eq h] at this

/-- Theorem S, given the two steps -/
theorem obstruction_theorem_of (hM : MixedStep) (hC : CubicStep) : Stmt.ObstructionTheorem := by
  intro n core
  suffices H : ∀ m, ∀ A : Finset (ℕ × ℕ), (supp A).card = m → m < n → Oriented A → Subcubic A → Free A →
      Maps A by
    intro A o s c f; exact H _ A rfl c o s f
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro A hm hn o s f
  by_contra nm
  obtain ⟨B, hB, nB, mB⟩ := exists_least_sub (fun B => ¬ Maps B) A nm
  have cB : (supp B).card ≤ m := hm ▸ Finset.card_le_card (supp_mono hB)
  have L : Least B :=
    { ori := fun u v h k => o u v (hB h) (hB k)
      sub := fun v => (deg_mono hB v).trans (s v)
      free := fun S hS => f S (hS.trans hB)
      nomap := nB
      proper := fun C hC ne => not_not.1 (mB C hC ne)
      ih := fun C oC sC cC fC => ihm _ (by omega) C rfl (by omega) oC sC fC }
  by_cases tw : (twos B).Nonempty
  · obtain ⟨S, hS, oS⟩ := L.mixed_obs tw
    exact hM B L tw S hS oS
  · have t0 := Finset.not_nonempty_iff_eq_empty.1 tw
    refine hC B L t0 fun c => ?_
    by_contra k
    rcases Nat.lt_or_ge 8 (supp B).card with h8 | h8
    · exact nB (core B c h8 (by omega))
    · rcases Seven.orderEight B c (by omega) with h | h
      · exact nB h
      · exact L.free B subset_rfl h

end Seven.Obst
