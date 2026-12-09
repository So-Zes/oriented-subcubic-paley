module

public import Draft.Parts.Obst.MilestoneB
public import Draft.Parts.Obst.Beta

@[expose] public section

/-!
# Milestone A from the main theorem and the chain case

A cubic three-edge-connected relation without map to `paley` contains a member of the list. A sporadic member
is the whole relation (`copy_labelling`), and each sporadic list and its reversal map to `second`. The
remaining case, a chain inside a cubic three-edge-connected relation, is the proposition `ChainCubic`.
-/
namespace Seven.Obst
open Seven

/-- facts used for a cubic list on at most eight vertices -/
def Facts (L : Finset (Fin 8 × Fin 8)) : Prop :=
  (0 : Fin 8) ∈ supp L ∧ (∀ a ∈ supp L, deg L a = 3) ∧ ∃ h : Fin 8 → Fin 7, ∀ e ∈ L, second (h e.1) (h e.2)

theorem spor_facts : ∀ l ∈ sporadic, Facts l.toFinset ∧ Facts (l.map Prod.swap).toFinset := by
  intro l hl
  simp only [sporadic, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨⟨by decide +kernel, by decide +kernel, ![0, 3, 1, 6, 4, 5, 0, 0], by unfold second; decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, ![0, 2, 4, 3, 5, 6, 0, 0], by unfold second; decide +kernel⟩⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, ![0, 5, 6, 1, 2, 3, 0, 0], by unfold second; decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, ![0, 1, 3, 6, 4, 2, 0, 0], by unfold second; decide +kernel⟩⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, ![0, 2, 4, 6, 5, 1, 4, 2], by unfold second; decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, ![3, 1, 2, 6, 0, 5, 2, 3], by unfold second; decide +kernel⟩⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel, ![0, 4, 1, 2, 3, 1, 0, 6], by unfold second; decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, ![0, 1, 2, 3, 2, 4, 5, 6], by unfold second; decide +kernel⟩⟩

/-- the chain case: a chain inside a cubic three-edge-connected relation gives a map to `second` -/
def ChainCubic : Prop := ∀ {n : ℕ} (D : Fin n → Fin n → Prop), IsAsymmetric D → (∀ v, valency D v = 3) →
  ThreeConnected D → ∀ (A B : Finset (Fin n × Fin n)) (x y : Fin n), Forces false A x y → Forces true B x y →
  supp A ∩ supp B = {x, y} → A ∪ B ⊆ arcsRel D → ∃ c : Fin n → Fin 7, ∀ u v, D u v → second (c u) (c v)

theorem milestoneA_of (main : Stmt.MainTheorem) (chain : ChainCubic) : Stmt.MilestoneA := by
  intro n D asym cubic econn
  have three := threeConnected_of_edgeConnected econn
  have val : ∀ v, valency D v ≤ 3 := fun v => (cubic v).le
  by_cases hm : ∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v)
  · obtain ⟨f, hf⟩ := hm
    exact ⟨f, directed_of_tournament D paley paley_extension.1 f hf⟩
  · obtain ⟨S, oS, hS⟩ := not_not.1 (mt (main D asym val).2 hm)
    have sub : S ⊆ arcsRel D := fun e he => mem_arcsRel.2 (hS e he)
    have hcut : ∀ X : Finset (Fin n), X ⊂ Finset.univ → X.Nonempty → (cut (arcsRel D) X).Nonempty :=
      fun X hX hn => Finset.card_pos.1 (by rw [card_cut_arcsRel]; have := three X hX hn; omega)
    cases oS with
    | chain hA hB d =>
      obtain ⟨c, hc⟩ := chain D asym cubic three _ _ _ _ hA hB d sub
      exact ⟨c, directed_of_tournament D second second_tournament c hc⟩
    | sporadic l hl g hg =>
      obtain ⟨⟨h0m, hd, h0, hs⟩, -⟩ := spor_facts l hl
      rw [arcsOf_eq_ren] at sub
      exact copy_labelling asym hcut val hd h0m h0 hs hg sub
    | sporadicRev l hl g hg =>
      obtain ⟨-, ⟨h0m, hd, h0, hs⟩⟩ := spor_facts l hl
      rw [arcsOf_eq_ren] at sub
      exact copy_labelling asym hcut val hd h0m h0 hs (by rwa [supp_toFinset_swap']) sub

/-- checkpoint C from Theorem S and the chain case -/
theorem checkpointC_of (S : Stmt.ObstructionTheorem) (chain : ChainCubic) : Stmt.CheckpointC := fun core =>
  have main : Stmt.MainTheorem := main_theorem_of S core
  ⟨main, milestoneA_of main chain, milestoneB_of main⟩

end Seven.Obst
