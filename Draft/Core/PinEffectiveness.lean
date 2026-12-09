module

public import Draft.Core.HitClusters

@[expose] public section

/-!
# Effective arcs of a cluster

At either terminal of an equality-forcing half, the last square or diamond
gives two common neighbours with matching directions. Thus an ineffective
mark on an arc essential to the cluster has a stronger local certificate
than the two undirected triangles of §13.1. In particular the centre arc of
a diamond fails this test.
-/

namespace Seven

open Finset

section CommonNeighbours

variable {V : Type*} {A B : Finset (V × V)} {x y z : V}

/-- Both arcs at the common neighbour point the same way. -/
def Aligned (A : Finset (V × V)) (x y z : V) : Prop :=
  ((x,z) ∈ A ∧ (y,z) ∈ A) ∨ ((z,x) ∈ A ∧ (z,y) ∈ A)

def DoubleAligned (A : Finset (V × V)) (x y : V) : Prop :=
  ∃ u v, u ≠ v ∧ Aligned A x y u ∧ Aligned A x y v

theorem Aligned.mono (h : Aligned A x y z) (sub : A ⊆ B) : Aligned B x y z :=
  h.imp (fun p => ⟨sub p.1, sub p.2⟩) (fun p => ⟨sub p.1, sub p.2⟩)

theorem DoubleAligned.mono (h : DoubleAligned A x y) (sub : A ⊆ B) : DoubleAligned B x y := by
  obtain ⟨u,v,ne,a,b⟩ := h
  exact ⟨u,v,ne,a.mono sub,b.mono sub⟩

private theorem aligned_symm (h : Aligned A x y z) : Aligned A y x z :=
  h.imp And.symm And.symm

variable [DecidableEq V]

private theorem forcing_terminals {k : Bool} (h : Forces k A x y) :
    x ≠ y ∧ (k = true → DoubleAligned A x y) := by
  induction h with
  | alpha ne => exact ⟨ne, fun eq => (Bool.false_ne_true eq).elim⟩
  | @beta x y z nd =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    exact ⟨nd.1.1, fun eq => (Bool.false_ne_true eq).elim⟩
  | @gamma x y s t nd =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    refine ⟨nd.1.1, fun _ => ⟨s,t,nd.2.2.1.1, Or.inr ?_, Or.inl ?_⟩⟩ <;> simp
  | @square s A a b x y _ _ _ xy ih =>
    refine ⟨xy, fun _ => ⟨a,b,ih.1,?_,?_⟩⟩
    all_goals cases s <;> simp [Aligned, square]
  | join _ _ _ xy _ => exact ⟨xy, fun eq => (Bool.false_ne_true eq).elim⟩
  | swap _ ih =>
    refine ⟨ih.1.symm, fun eq => ?_⟩
    obtain ⟨u,v,ne,a,b⟩ := ih.2 eq
    exact ⟨u,v,ne,aligned_symm a,aligned_symm b⟩

theorem Forces.doubleAligned (h : Forces true A x y) : DoubleAligned A x y :=
  (forcing_terminals h).2 rfl

end CommonNeighbours

/-- The S2 pivot with the two possible neighbours named. The degree assertion
at a used arm comes from the minimum degree of an obstruction. -/
def BetaPivot : Prop :=
  ∀ (S : ArcPin.ArcSet), Obstruction S → ∀ z ∈ supp S, ∀ a b : ℕ, a ≠ b →
    (∀ w, Nb S z w → w = a ∨ w = b) → Forces true (del S {z}) a b

/-- Closing the terminals with either orientation of the old arc gives the
reclosure used to pull obstructions back in §13.2. -/
theorem BetaPivot.reclose (pivot : BetaPivot) : RecloseBeta := by
  intro S ob z hz a b ab port
  have f := pivot S ob z hz a b ab port
  obtain ⟨w, _, _, joint, _⟩ := f.doubleAligned
  have ha : a ∈ supp (del S {z}) := joint.elim
    (fun m => left_mem_supp m.1) (fun m => right_mem_supp m.1)
  have hb : b ∈ supp (del S {z}) := joint.elim
    (fun m => left_mem_supp m.2) (fun m => right_mem_supp m.2)
  have cut : supp {(a,b)} ∩ supp (del S {z}) = {a,b} := by
    rw [supp_singleton, inter_eq_left.2 (insert_subset ha (singleton_subset_iff.2 hb))]
  simpa only [singleton_union] using Obstruction.chain (.alpha ab) f cut

namespace ArcPin

/-- All untouched arcs remain across the pin whether or not its arc occurs. -/
theorem erased_subset (p : ArcPin) (C : ArcSet) : C.erase p.old ⊆ p.expand C := by
  by_cases used : p.old ∈ C
  · simpa only [expand, ite_eq_left used] using
      (subset_union_left : C.erase p.old ⊆ C.erase p.old ∪ p.arcs)
  · simpa only [expand, ite_eq_right used] using erase_subset p.old C

/-- A surviving obstruction certifies ineffectiveness for either kind of
element. In particular this applies to the extra arc of a long necklace. -/
theorem ineffective_of_surviving (p : ArcPin) {C S : ArcSet} (noMap : Stmt.ObstructionNoMap)
    (bad : Obstruction S) (sub : S ⊆ C.erase p.old) : ¬ p.Effective C := by
  intro good
  unfold Effective at good
  split at good
  · exact noMap S bad (good.mono sub)
  · exact noMap S bad (good.mono (sub.trans (p.erased_subset C)))

end ArcPin

/-- Section 13.1 for an arc used by every obstruction of the cluster.
It covers every such run and every such mark with fewer than two aligned
common neighbours. -/
theorem CoreFailure.effective_of_no_doubleAligned {n G} (h : CoreFailure n G)
    (smallMaps : Stmt.ObstructionTheorem) (pivot : BetaPivot) (p : ArcPin) (C : ArcPin.ArcSet)
    (used : p.old ∈ C) (fresh : p.middle ∉ supp C)
    (o : Oriented (p.expand C)) (d : Subcubic (p.expand C))
    (small : (supp (p.expand C)).card < (supp G).card)
    (hit : ∀ S ⊆ C, Obstruction S → p.old ∈ S)
    (allowed : p.fromLeft ≠ p.fromRight → ¬ DoubleAligned (C.erase p.old) p.left p.right) :
    p.Effective C := by
  have kept := p.erased_subset C
  have free (S : ArcPin.ArcSet) (sub : S ⊆ C.erase p.old) (ob : Obstruction S) : False :=
    notMem_erase _ _ (sub (hit S (sub.trans (erase_subset _ _)) ob))
  unfold ArcPin.Effective
  split
  · exact h.map_smaller smallMaps (o.mono kept) (d.mono kept)
      (lt_of_le_of_lt (card_le_card (supp_mono kept)) small) free
  rename_i opposed
  apply h.map_smaller smallMaps o d small
  intro S sub bad
  rw [ArcPin.expand, ite_eq_left used] at sub
  have old : del S {p.middle} ⊆ C.erase p.old := by
    intro e he
    obtain ⟨hs, h₁, h₂⟩ := mem_del.1 he
    rcases mem_union.1 (sub hs) with ok | new
    · exact ok
    rcases ArcPin.touches new with eq | eq
    · exact (h₁ (mem_singleton.2 eq)).elim
    · exact (h₂ (mem_singleton.2 eq)).elim
  by_cases hz : p.middle ∈ supp S
  · have ports (w : ℕ) (hw : Nb S p.middle w) : w = p.left ∨ w = p.right := by
      rcases nb_union.1 (hw.mono sub) with outside | new
      · exact (fresh (supp_mono (erase_subset _ _) outside.left_mem)).elim
      · exact ArcPin.neighbours new
    exact allowed opposed ((pivot S bad _ hz _ _ p.distinct ports).doubleAligned.mono old)
  · rw [del_eq_self (disjoint_singleton_right.2 hz)] at old
    exact free S old bad

end Seven
