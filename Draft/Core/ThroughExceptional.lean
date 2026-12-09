module

public import Draft.Core.DoubleStarDiagram
public import Draft.Core.ThroughOrdinary
public import Draft.Core.DoubleQuery
public import Draft.Core.PatchBoundary

@[expose] public section

/-!
# The two exceptional surgeries on a through pentagon

Two disjoint arcs between rim ports cannot be refused. For the
directed-pentagon exception, place the auxiliary source and sink on two
vacated vertex names. Removing the mark leaves a graph of girth five.
-/

namespace Seven.Through
open NamedQuery

variable {G : Finset (ℕ × ℕ)} {v s : Fin 5 → ℕ} {p r : ℕ} {n : ℕ}

theorem Rim.realize_two (rim : Rim G v s) (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (e f : Fin 5 × Fin 5)
    (matched : Matched {e,f}) (apart : PairTable.Apart e f) :
    ∃ g, QMap (del G (range v)) g ∧ paley (g (s e.1)) (g (s e.2)) ∧ paley (g (s f.1)) (g (s f.2)) := by
  have never (i j : Fin 5) : (s i,s j) ∉ G := fun arc => rim.independent girth sep i j (Or.inl arc)
  have cut := rim.chart.cut_size h.graph.oriented (Function.injective_id : Function.Injective pentagon.spot)
  have x : (range v).Nonempty := ⟨v 0,mem_range.2 ⟨0,rfl⟩⟩
  rcases named_two h theoremS obstruction_tip_square girth rim.chart.subset x s (rim.different girth)
      rim.chart.outerAt e f matched apart (never _ _) (never _ _) (h.graph.no_five_exception cut _ _) with
      good | ⟨j,seen⟩
  · exact good
  · have anyDisclosure : ∀ i : Fin 3, (disclosures e f i).Nonempty := by
      intro i
      fin_cases i <;> apply Finset.insert_nonempty
    obtain ⟨k,hk⟩ := anyDisclosure j
    exact (never k.1 k.2 (seen k hk)).elim

def forkNames (v s : Fin 5 → ℕ) : Fin 6 → ℕ := [v 0,v 1,s 1,s 2,s 3,s 4].get

theorem fork_end (v s : Fin 5 → ℕ) (i : Fin 4) :
    DoubleStar.ends (forkNames v s) i = s i.succ := by fin_cases i <;> rfl

theorem fork_injective (rim : Rim G v s) (girth : Girth5 G) : Function.Injective (forkNames v s) := by
  have d := rim.different girth
  have tail : [s 1,s 2,s 3,s 4].Nodup := (by decide +kernel : ([1,2,3,4] : List (Fin 5)).Nodup).map d
  apply List.nodup_iff_injective_get.1
  exact List.nodup_cons.2 ⟨by simp [rim.copy.1.ne (by decide : (0 : Fin 5) ≠ 1),
    fun i => (rim.chart.patch.outer 0 i).symm],
    List.nodup_cons.2 ⟨by simp [fun i => (rim.chart.patch.outer 1 i).symm],tail⟩⟩

theorem Arm.fork (arm : Arm G v s p r) (h : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) :
    ∃ g, QMap (del G (range (inside v s))) g ∧ ForkLabels (g ∘ ports s p r) := by
  let X := range (inside v s)
  let B := del G X
  let M := insert (r,p) B
  let u := forkNames v s
  let T := DoubleStar.graft u
  have hp : OuterAt G X p := arm.outer_at girth sep 0
  have hr : OuterAt G X r := arm.outer_at girth sep 1
  have no : (p,r) ∉ G := fun edge => girth.three _ _ _ arm.star.nb₂.symm arm.star.nb₃ (Or.inl edge)
  have inc (i : Fin 5) : v i ∈ X := mem_range.2 ⟨i.castSucc,Fin.snoc_castSucc _ _ _⟩
  have after : supp M ⊆ supp G \ X := supp_insert_exterior hr.mem_exterior hp.mem_exterior
  have absent (i : Fin 5) : v i ∉ supp M := fun m => (Finset.mem_sdiff.1 (after m)).2 (inc i)
  have emptyAt (i : Fin 5) : v i ∉ supp B := fun m => (Finset.mem_sdiff.1 (supp_del m)).2 (inc i)
  have room (i : Fin 4) : deg M (DoubleStar.ends u i) ≤ 2 := by
    have outer := arm.outer_at girth sep (tailPort i)
    rw [tail_name] at outer
    have far := (arm.apart girth sep).2 i.succ
    have bd := deg_insert_le B r p (s i.succ)
    simp only [ite_eq_right far.2,ite_eq_right far.1,Nat.zero_add] at bd
    rw [fork_end]
    exact bd.trans (outer.capacity h.graph.oriented h.subcubic)
  have inj := fork_injective arm.rim girth
  have om : Oriented M := oriented_insert.2 ⟨arm.star.bc.symm,fun arc => no (del_subset arc),h.graph.oriented.del X⟩
  have dm : Subcubic M := subcubic_insert_ports (h.subcubic.del X) arm.star.bc.symm
    (hr.capacity h.graph.oriented h.subcubic) (hp.capacity h.graph.oriented h.subcubic)
  have ⟨o,d⟩ := DoubleStar.legal inj om dm (absent 0) (absent 1) room
  have base : Girth5 (B ∪ T) := by
    apply DoubleStar.girth inj (girth.del X) (emptyAt 0) (emptyAt 1)
    · intro i j edge
      rw [fork_end,fork_end] at edge
      exact arm.rim.independent girth sep _ _ (nb_del.1 edge).1
    · intro m a b
      exact arm.rim.no_common girth sep 1 m (nb_del.1 a).1 (nb_del.1 b).1
    · intro m a b
      exact arm.rim.no_common girth sep 3 m (nb_del.1 a).1 (nb_del.1 b).1
  have support : supp (M ∪ T) ⊆ (supp G \ X) ∪ {v 0,v 1} := by
    rw [supp_union]
    refine Finset.union_subset (after.trans Finset.subset_union_left) ?_
    intro w hw
    change w ∈ supp (ren u DoubleStar.model) at hw
    rw [supp_ren] at hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hw
    have ext (j : Fin 4) := Finset.mem_union_left ({v 0,v 1} : Finset ℕ)
      ((arm.outer_at girth sep (tailPort j)).mem_exterior)
    fin_cases i
    · exact Finset.mem_union_right _ (Finset.mem_insert_self ..)
    · exact Finset.mem_union_right _ (by simp [u,forkNames])
    · exact ext 0
    · exact ext 1
    · exact ext 2
    · exact ext 3
  have less := smaller_of_exterior arm.subset support (by
    have two := Finset.card_insert_le (v 0) ({v 1} : Finset ℕ)
    rw [Finset.card_singleton] at two
    have six := arm.size
    change _ < (range (inside v s)).card
    omega)
  obtain ⟨g,map⟩ := h.map_smaller theoremS o d less (by
    change ∀ S ⊆ insert (r,p) B ∪ T, ¬ Obstruction S
    rw [Finset.insert_union]
    exact free_insert_of_girth short_after_erase base _)
  have gm := (qmap_union.1 map).1
  have tree := (qmap_ren.1 (qmap_union.1 map).2 : QMap DoubleStar.model (g ∘ u))
  exact ⟨g,fun e he => gm e (Finset.mem_insert_of_mem he),gm _ (Finset.mem_insert_self ..),g (v 0),g (v 1),
    tree (0,2) (by decide),tree (0,3) (by decide),tree (0,1) (by decide),tree (4,1) (by decide),tree (5,1) (by decide)⟩

end Seven.Through
