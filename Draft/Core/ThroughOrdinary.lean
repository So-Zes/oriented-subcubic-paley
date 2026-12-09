module

public import Draft.Core.ThroughObstructions
public import Draft.Core.NamedQueries
public import Draft.Core.EndFacts

@[expose] public section

/-!
# Realizing the ordinary through-pentagon requests

The mark joins the two ends of the directed path through the smooth
neighbour. The remaining requests use four independent rim ports.
The six removed sites give room for every new inequality vertex.
-/

namespace Seven.Through
open NamedQuery

variable {G : Finset (ℕ × ℕ)} {v s : Fin 5 → ℕ} {p r : ℕ}

theorem Arm.usable (arm : Arm G v s p r) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (e : Fin 6 × Fin 6) (ok : Usable e) : (ports s p r e.2,ports s p r e.1) ∉ G := by
  rcases ok with rfl | ⟨i,j,rfl⟩
  · exact fun edge => girth.three _ _ _ arm.star.nb₂.symm arm.star.nb₃ (Or.inl edge)
  · simp only [tail_name]
    exact fun edge => arm.rim.independent girth sep _ _ (Or.inl edge)

theorem Arm.interior (arm : Arm G v s p r) (e : Fin 6 × Fin 6) (he : e ∈ Frame.inner) :
    Nb G (inside v s e.1) (inside v s e.2) := by
  change e ∈ [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5)] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact arm.rim.step 0
  · exact arm.rim.step 1
  · exact arm.rim.step 2
  · exact arm.rim.step 3
  · exact arm.rim.step 4
  · exact arm.rim.port 0

theorem Arm.realize {n : ℕ} (arm : Arm G v s p r) (table : Frame.ModelTable) (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (D R : Finset (Fin 6 × Fin 6))
    (matchable : Matched (D ∪ R)) (few : D.card ≤ 3) (room : R.card < 6) (allowed : ∀ e ∈ D, Usable e) :
    ∃ f, QMap (del G (range (inside v s))) f ∧
      (∀ e ∈ D, paley (f (ports s p r e.1)) (f (ports s p r e.2))) ∧
      ∀ e ∈ R, f (ports s p r e.1) ≠ f (ports s p r e.2) := by
  let u := ports s p r
  let X := range (inside v s)
  let A := D.image (push u)
  let B := R.image (push u)
  have union : A ∪ B = (D ∪ R).image (push u) := by rw [Finset.image_union]
  obtain ⟨disjoint,distinct⟩ := matched_image matchable u (arm.outer_injective girth sep)
  rw [←union] at disjoint distinct
  have direct : A ⊆ A ∪ B := Finset.subset_union_left
  have named (e) (he : e ∈ A ∪ B) (w : ℕ) (hw : w ∈ portPair e) : ∃ i, u i = w := by
    rw [union] at he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.1 he
    rcases Finset.mem_insert.1 hw with eq | mem
    · exact ⟨a.1,eq.symm⟩
    · exact ⟨a.2,(Finset.mem_singleton.1 mem).symm⟩
  have outer (e) (he : e ∈ A ∪ B) (w : ℕ) (hw : w ∈ portPair e) : OuterAt G X w := by
    obtain ⟨i,rfl⟩ := named e he w hw
    exact arm.outer_at girth sep i
  have opp (e) (he : e ∈ A) : (e.2,e.1) ∉ G := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.1 he
    exact arm.usable girth sep a (allowed a ha)
  have out := (legal_direct_requests h.graph.oriented h.subcubic (disjoint.mono direct)
    (fun e he => distinct e (direct he)) (fun e he => outer e (direct he)) opp).2.2
  have free := Frame.matched_free table (inside v s) u arm.inner_injective arm.interior arm.contact girth sep
    (disjoint.mono direct) (Finset.card_image_le.trans few) out (fun e he => named e (direct he))
  obtain ⟨f,map,diff⟩ := h.requests_free theoremS obstruction_tip_square girth arm.subset A B free
    (Finset.card_image_le.trans_lt (arm.size.symm ▸ room)) disjoint distinct outer opp
  exact ⟨f,(qmap_union.1 map).1,fun e he => (qmap_union.1 map).2 _ (Finset.mem_image_of_mem _ he),
    fun e he => diff _ (Finset.mem_image_of_mem _ he)⟩

end Seven.Through
