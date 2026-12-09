module

public import Draft.Parts.Arcs.ObsTransport

@[expose] public section

/-!
# Counting missing arcs in a spanning obstruction

Split the vertices into two layers. Keep the obstruction on the first
layer and replace each missing arc by two crossing arcs. The degrees on
the first layer equal the original degrees. The degrees on the second
layer count the missing incidences. Each missing arc contributes two to
the attachment bound.
-/

namespace Seven

/-- The cut bound for an obstruction in an oriented subcubic graph. -/
def ObstructionAttachment : Prop :=
  ∀ {V : Type} [DecidableEq V] (A B : Finset (V × V)), Obstruction A → A ⊆ B →
    Subcubic B → Oriented B → (cut B (supp A)).card ≤ 2

namespace Completion

abbrev E := ℕ × ℕ
abbrev LiftE := (ℕ × Bool) × (ℕ × Bool)

private def put (l r : Bool) (e : E) : LiftE := ((e.1,l),(e.2,r))

private theorem put_inj (l r : Bool) : Function.Injective (put l r) := by
  intro e f eq
  exact congrArg (fun x : LiftE => (x.1.1,x.2.1)) eq

private def lift (l r : Bool) (A : Finset E) : Finset LiftE := A.image (put l r)

private theorem card_lift (l r : Bool) (A : Finset E) : (lift l r A).card = A.card :=
  Finset.card_image_of_injective _ (put_inj l r)

private theorem project {e : LiftE} {A : Finset E} {l r : Bool} (h : e ∈ lift l r A) :
    (e.1.1,e.2.1) ∈ A ∧ e.1.2 = l ∧ e.2.2 = r := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.1 h
  exact ⟨hx,rfl,rfl⟩

private theorem inc_count (A : Finset E) (v : ℕ) (k l r : Bool) :
    deg (lift l r A) (v,k) = ∑ e ∈ A,
      ((if e.1 = v ∧ l = k then 1 else 0) + if e.2 = v ∧ r = k then 1 else 0) := by
  rw [deg_eq_sum, lift, Finset.sum_image (put_inj l r).injOn]
  simp only [put, Prod.mk.injEq]

private theorem diagonal_count (A : Finset E) (v : ℕ) (k : Bool) :
    deg (lift false false A) (v,k) = if k then 0 else deg A v := by
  rw [inc_count]
  cases k <;> simp [deg_eq_sum]

private theorem crossing_count (A : Finset E) (v : ℕ) (k : Bool) :
    deg (lift false true A) (v,k) + deg (lift true false A) (v,k) = deg A v := by
  rw [inc_count,inc_count,deg_eq_sum A v]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases k <;> by_cases a : e.1 = v <;> by_cases b : e.2 = v <;> simp [a,b]

theorem spanning_missing {S J : Finset E} (bound : ObstructionAttachment) (bad : Obstruction S)
    (inc : S ⊆ J) (spans : supp S = supp J) (ori : Oriented J) (sub : Subcubic J) :
    (J \ S).card ≤ 1 := by
  let D := J \ S
  let A := lift false false S
  let U := lift false true D
  let L := lift true false D
  let H := A ∪ (U ∪ L)
  have dj : D ⊆ J := Finset.sdiff_subset
  have dis : Disjoint S D := Finset.disjoint_left.2 fun _ hs hd => (Finset.mem_sdiff.1 hd).2 hs
  have reunite : S ∪ D = J := Finset.union_sdiff_of_subset inc
  have oriented : Oriented H := by
    have old {e : LiftE} (he : e ∈ H) : (e.1.1,e.2.1) ∈ J := by
      rcases Finset.mem_union.1 he with a | other
      · exact inc (project a).1
      · exact (Finset.mem_union.1 other).elim (fun k => dj (project k).1) (fun k => dj (project k).1)
    intro v w h k
    exact ori v.1 w.1 (old h) (old k)
  have degree : Subcubic H := by
    rintro ⟨v,k⟩
    have upper := deg_union_le A (U ∪ L) (v,k)
    have split := deg_union_le U L (v,k)
    have base := diagonal_count S v k
    change deg A (v,k) = _ at base
    have cross := crossing_count D v k
    change deg U (v,k) + deg L (v,k) = _ at cross
    have sum := deg_union dis v
    rw [reunite] at sum
    change deg (A ∪ (U ∪ L)) (v,k) ≤ 3
    have d₃ := sub v
    cases k <;> simp only [Bool.false_eq_true,ite_true,ite_false] at base <;> omega
  have lifted : Obstruction A := bad.ren (g := fun v => (v,false))
    (fun _ _ _ _ eq => congrArg Prod.fst eq)
  have diagonal : ∀ v k, (v,k) ∈ supp A ↔ v ∈ supp S ∧ k = false := by
    intro v k
    change (v,k) ∈ supp (ren (fun v => (v,false)) S) ↔ _
    simp only [supp_ren,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨x,h,eq,flag⟩
      exact ⟨eq ▸ h,flag.symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨v,h,rfl,rfl⟩
  have allCross : U ∪ L ⊆ cut H (supp A) := by
    intro e he
    apply mem_cut.2 ⟨Finset.mem_union_right A he,?_⟩
    rcases Finset.mem_union.1 he with up | down
    · obtain ⟨edge,l,r⟩ := project up
      have vS : e.1.1 ∈ supp S := spans ▸ fst_mem_supp (dj edge)
      exact fun same => Bool.false_ne_true.symm (r.symm.trans
        ((diagonal _ _).1 (same.1 ((diagonal _ _).2 ⟨vS,l⟩))).2)
    · obtain ⟨edge,l,r⟩ := project down
      have vS : e.2.1 ∈ supp S := spans ▸ snd_mem_supp (dj edge)
      exact fun same => Bool.false_ne_true.symm (l.symm.trans
        ((diagonal _ _).1 (same.2 ((diagonal _ _).2 ⟨vS,r⟩))).2)
  have separated : Disjoint U L := Finset.disjoint_left.2 fun _ up down =>
    Bool.false_ne_true ((project up).2.1.symm.trans (project down).2.1)
  have count := Finset.card_le_card allCross
  rw [Finset.card_union_of_disjoint separated] at count
  change (lift false true D).card + (lift true false D).card ≤ _ at count
  rw [card_lift,card_lift] at count
  have := bound A H lifted Finset.subset_union_left degree oriented
  change D.card ≤ 1
  omega

theorem spanning_completion {S J : Finset E} (bound : ObstructionAttachment) (bad : Obstruction S)
    (inc : S ⊆ J) (spans : supp S = supp J) (ori : Oriented J) (sub : Subcubic J) :
    J = S ∨ ∃ e, e ∉ S ∧ J = insert e S := by
  have bound := spanning_missing bound bad inc spans ori sub
  by_cases empty : J \ S = ∅
  · exact Or.inl (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 empty) inc)
  · have pos := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 empty)
    obtain ⟨e, eq⟩ := Finset.card_eq_one.1 (by omega : (J \ S).card = 1)
    have he : e ∈ J \ S := eq ▸ Finset.mem_singleton_self _
    have union := Finset.union_sdiff_of_subset inc
    rw [eq] at union
    exact Or.inr ⟨e, (Finset.mem_sdiff.1 he).2, by simpa using union.symm⟩

end Completion
end Seven
