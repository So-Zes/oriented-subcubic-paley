module

public import Draft.Parts.Obst.ChainCubic

@[expose] public section

/-!
# Members of the list in cubic graphs without small cuts: the three shapes

`cub_cls`: if B is oriented, cubic, without nontrivial cut of fewer than three arcs, and contains a member of
the list, then B is a chain without β end (both halves), a necklace, or a copy of a sporadic list or of its
reversal.
-/
namespace Seven.Obst
open Seven

variable {V : Type*} [DecidableEq V]

theorem cub_cls {B S : Finset (V × V)} (c : Cub B) (s : S ⊆ B) (h : Obstruction S) :
    (∃ (A P : Finset (V × V)) (x y : V), FN false A x y ∧ FN true P x y ∧ supp A ∩ supp P = {x, y} ∧
      B = A ∪ P) ∨
    Necklace B ∨
    (∃ l ∈ sporadic, ∃ g : Fin 8 → V, Set.InjOn g ↑(supp l.toFinset) ∧
      (B = arcsOf g l ∨ B = arcsOf g (l.map Prod.swap))) := by
  classical
  cases h with
  | @chain A P x y hA hP d =>
    have d' : supp P ∩ supp A = {x, y} := by rw [Finset.inter_comm]; exact d
    rcases forces_cases hA with hA' | ⟨z, hA'⟩ <;> rcases forces_cases hP with hP' | ⟨z', hP'⟩
    · left
      obtain ⟨-, ex⟩ := chain_core c hA'.low hP'.low d s (fun _ h => by cases h) (fun _ h => by cases h)
      refine ⟨A, P, x, y, hA', hP', d, Finset.Subset.antisymm (fun e he => ?_) s⟩
      by_contra hS
      rcases ex e he hS e.1 (Or.inl rfl) with h | h <;> cases h
    · exfalso
      obtain ⟨-, ex⟩ := chain_core c hA'.low hP'.low d s (fun _ h => by cases h)
        (fun _ h => by cases h; exact hP'.deg_mid)
      have disj := chain_disjoint hA'.low hP'.low d
      have dz : deg (A ∪ P) z' = 2 := by
        rw [deg_union disj, hP'.deg_mid, deg_eq_zero.2 (hP'.not_other d')]
      have zB : z' ∈ supp B := supp_mono s (supp_mono Finset.subset_union_right hP'.mid_mem)
      obtain ⟨e, he, hS, -⟩ := deg_lt_exists s (v := z') (by rw [dz, c.cubic z' zB]; omega)
      have k1 := ex e he hS e.1 (Or.inl rfl)
      have k2 := ex e he hS e.2 (Or.inr rfl)
      simp only [Option.some.injEq, reduceCtorEq, false_or] at k1 k2
      exact c.noloop he (k1.symm.trans k2)
    · exfalso
      obtain ⟨-, ex⟩ := chain_core c hA'.low hP'.low d s (fun _ h => by cases h; exact hA'.deg_mid)
        (fun _ h => by cases h)
      have disj := chain_disjoint hA'.low hP'.low d
      have dz : deg (A ∪ P) z = 2 := by
        rw [deg_union disj, hA'.deg_mid, deg_eq_zero.2 (hA'.not_other d)]
      have zB : z ∈ supp B := supp_mono s (supp_mono Finset.subset_union_left hA'.mid_mem)
      obtain ⟨e, he, hS, -⟩ := deg_lt_exists s (v := z) (by rw [dz, c.cubic z zB]; omega)
      have k1 := ex e he hS e.1 (Or.inl rfl)
      have k2 := ex e he hS e.2 (Or.inr rfl)
      simp only [Option.some.injEq, reduceCtorEq, or_false] at k1 k2
      exact c.noloop he (k1.symm.trans k2)
    · right; left
      obtain ⟨-, ex⟩ := chain_core c hA'.low hP'.low d s (fun _ h => by cases h; exact hA'.deg_mid)
        (fun _ h => by cases h; exact hP'.deg_mid)
      have ends : ∀ e ∈ B, e ∉ A ∪ P → (e = (z, z') ∨ e = (z', z)) := by
        intro e he hS
        have k1 := ex e he hS e.1 (Or.inl rfl)
        have k2 := ex e he hS e.2 (Or.inr rfl)
        simp only [Option.some.injEq] at k1 k2
        have nl := c.noloop he
        obtain ⟨a, b⟩ := e
        simp only at k1 k2 nl
        rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
        · exact absurd rfl nl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl nl
      have disj := chain_disjoint hA'.low hP'.low d
      have dz : deg (A ∪ P) z = 2 := by
        rw [deg_union disj, hA'.deg_mid, deg_eq_zero.2 (hA'.not_other d)]
      have zB : z ∈ supp B := supp_mono s (supp_mono Finset.subset_union_left hA'.mid_mem)
      obtain ⟨e, he, hS, -⟩ := deg_lt_exists s (v := z) (by rw [dz, c.cubic z zB]; omega)
      have only : ∀ e' ∈ B, e' ∉ A ∪ P → e' = e := by
        intro e' he' h'
        rcases ends e he hS with rfl | rfl <;> rcases ends e' he' h' with rfl | rfl
        · rfl
        · exact absurd he (c.ori _ _ he')
        · exact absurd he (c.ori _ _ he')
        · rfl
      have eqB : B = A ∪ P ∪ {e} := by
        ext e'
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro he'
          by_cases h' : e' ∈ A ∪ P
          · exact Or.inl (Finset.mem_union.1 h')
          · exact Or.inr (only e' he' h')
        · rintro (h' | rfl)
          · exact s (Finset.mem_union.2 h')
          · exact he
      refine ⟨A, P, x, y, z, z', hA', hP', d, ?_⟩
      rcases ends e he hS with rfl | rfl
      · exact Or.inl eqB
      · exact Or.inr eqB
  | sporadic l hl g hg =>
    right; right
    obtain ⟨⟨h0, hd, -⟩, -⟩ := spor_facts l hl
    refine ⟨l, hl, g, hg, Or.inl ?_⟩
    rw [arcsOf_eq_ren] at s ⊢
    have full : ∀ v ∈ supp (ren g l.toFinset), 3 ≤ deg (ren g l.toFinset) v := by
      intro v hv
      rw [supp_ren] at hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      rw [deg_ren hg ha, hd a ha]
    have ne : (ren g l.toFinset).Nonempty := by
      obtain ⟨w, hw⟩ := mem_supp.1 h0
      rcases hw with hw | hw
      · exact ⟨_, map_mem_ren hw⟩
      · exact ⟨_, map_mem_ren hw⟩
    have sl := sum_lower (S := ren g l.toFinset) ∅ (fun v hv => by simpa using full v hv)
    have sp := c.spans s ne (by rw [Finset.card_empty] at sl; omega)
    exact (c.eq_of_full s sp full).symm
  | sporadicRev l hl g hg =>
    right; right
    obtain ⟨-, ⟨h0, hd, -⟩⟩ := spor_facts l hl
    have hg' : Set.InjOn g ↑(supp (l.map Prod.swap).toFinset) := by rwa [supp_toFinset_swap']
    refine ⟨l, hl, g, hg, Or.inr ?_⟩
    rw [arcsOf_eq_ren] at s ⊢
    have full : ∀ v ∈ supp (ren g (l.map Prod.swap).toFinset), 3 ≤ deg (ren g (l.map Prod.swap).toFinset) v := by
      intro v hv
      rw [supp_ren] at hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      rw [deg_ren hg' ha, hd a ha]
    have ne : (ren g (l.map Prod.swap).toFinset).Nonempty := by
      obtain ⟨w, hw⟩ := mem_supp.1 h0
      rcases hw with hw | hw
      · exact ⟨_, map_mem_ren hw⟩
      · exact ⟨_, map_mem_ren hw⟩
    have sl := sum_lower (S := ren g (l.map Prod.swap).toFinset) ∅ (fun v hv => by simpa using full v hv)
    have sp := c.spans s ne (by rw [Finset.card_empty] at sl; omega)
    exact (c.eq_of_full s sp full).symm

end Seven.Obst
