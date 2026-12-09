module

public import Draft.Core.RequestPaths

@[expose] public section

/-!
# Equal boundary colours force two common neighbours

Attach a fresh directed two-arc path to the two terminals. A colour equality
prevents the augmented graph from mapping. Theorem S then provides an
obstruction that uses its new middle vertex, where the degree-two tip
theorem supplies the two common neighbours in the old graph.
-/

namespace Seven

open Finset

private def oneRequest {a b z : ℕ} (ab : a ≠ b) (az : a ≠ z) (bz : b ≠ z) : RequestPaths where
  pairs := {(a,b)}
  mid := fun _ => z
  ends := by
    intro p hp
    obtain rfl := mem_singleton.1 hp
    exact ab
  left_ne := by
    intro p hp
    obtain rfl := mem_singleton.1 hp
    exact az
  right_ne := by
    intro p hp
    obtain rfl := mem_singleton.1 hp
    exact bz
  separate := by
    intro p hp q hq different
    exact False.elim (different ((mem_singleton.1 hp).trans (mem_singleton.1 hq).symm))

theorem CoreFailure.square_of_forced_equal {n G} (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (noMap : Stmt.ObstructionNoMap) (tips : ObstructionTipSquare)
    {B : Finset (ℕ × ℕ)} {U : Finset ℕ} {a b : ℕ} (o : Oriented B) (d : Subcubic B)
    (support : supp B ⊆ U) (aU : a ∈ U) (bU : b ∈ U) (ab : a ≠ b)
    (small : U.card + 1 < (supp G).card) (ra : deg B a ≤ 2) (rb : deg B b ≤ 2)
    (mapped : Maps B) (forced : ∀ f, QMap B f → f a = f b) :
    ∃ p q, p ≠ q ∧ Nb B a p ∧ Nb B b p ∧ Nb B a q ∧ Nb B b q := by
  obtain ⟨z,fresh⟩ := exists_fresh U
  have az : a ≠ z := fun eq => fresh (eq ▸ aU)
  have bz : b ≠ z := fun eq => fresh (eq ▸ bU)
  let P := oneRequest ab az bz
  have pair : (a,b) ∈ P.pairs := mem_singleton_self _
  have fr : ∀ q ∈ P.pairs, P.mid q ∉ supp B := fun _ _ h => fresh (support h)
  have room : ∀ q ∈ P.pairs, deg B q.1 ≤ 2 ∧ deg B q.2 ≤ 2 := by
    intro q hq
    obtain rfl : q = (a,b) := mem_singleton.1 hq
    exact ⟨ra,rb⟩
  have base : B ⊆ P.graph B := subset_union_left
  have edges {e : ℕ × ℕ} (he : e ∈ P.graph B) : e ∈ B ∨ e = (a,z) ∨ e = (z,b) := by
    rcases P.edge.1 he with old | ⟨q,hq,ep⟩
    · exact Or.inl old
    · obtain rfl : q = (a,b) := mem_singleton.1 hq
      exact Or.inr (by simpa [P,oneRequest,via] using ep)
  have path : via (a,b) z ⊆ P.graph B := fun _ he => P.edge.2 (Or.inr ⟨(a,b),pair,he⟩)
  have size : (supp (P.graph B)).card < (supp G).card := by
    have sub : supp (P.graph B) ⊆ insert z U := by
      intro v hv
      obtain ⟨w,h⟩ := mem_supp.1 hv
      rcases h with h | h
      · rcases edges h with old | h | h
        · exact mem_insert_of_mem (support (left_mem_supp old))
        · rw [show v = a from congrArg Prod.fst h]
          exact mem_insert_of_mem aU
        · rw [show v = z from congrArg Prod.fst h]
          exact mem_insert_self ..
      · rcases edges h with old | h | h
        · exact mem_insert_of_mem (support (right_mem_supp old))
        · rw [show v = z from congrArg Prod.snd h]
          exact mem_insert_self ..
        · rw [show v = b from congrArg Prod.snd h]
          exact mem_insert_of_mem bU
    exact lt_of_le_of_lt ((card_le_card sub).trans (card_insert_le ..)) small
  have bad : ¬ Maps (P.graph B) := by
    rintro ⟨f,hf⟩
    apply labels_ne_of_request hf (path (mem_insert_self ..))
      (path (mem_insert_of_mem (mem_singleton_self _)))
    exact forced f (fun e he => hf e (base he))
  obtain ⟨S,sub,ob⟩ := failure.obstruction_smaller theoremS (P.oriented o fr) (P.subcubic o d fr room) size bad
  have used : z ∈ supp S := by
    by_contra outside
    apply noMap S ob
    obtain ⟨f,colour⟩ := mapped
    refine ⟨f,fun e he => ?_⟩
    apply colour e
    rcases edges (sub he) with old | rfl | rfl
    · exact old
    · exact False.elim (outside (snd_mem_supp he))
    · exact False.elim (outside (fst_mem_supp he))
  have tip : RequestTip B (P.graph B) z a b := P.tip fr pair (fun _ h => h) (fun _ h => h)
  obtain ⟨p,q,pq,pz,qz,ap,bp,aq,bq⟩ := tips S ob z used a b fun w nb => tip.neighbours w (nb.mono sub)
  exact ⟨p,q,pq,tip.left_old p pz (ap.mono sub),tip.right_old p pz (bp.mono sub),
    tip.left_old q qz (aq.mono sub),tip.right_old q qz (bq.mono sub)⟩

end Seven
