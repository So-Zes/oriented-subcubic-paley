module

public import Draft.Core.MovePlacement
public import Draft.Core.TruncatedSlots

@[expose] public section

/-! # The budgets of the actual reduced graph

Each mark is charged at its kept arm's normalized position. A paired mark
has one extra charge at the other arm. The distribution of these charges
on the chosen legs yields the three budgets in §15.
-/

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}
local notation "N" => u :: (mid ++ [w])
local notation "P" => legs.runIndex girth

noncomputable def slots {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel))
    (ctx : TreeContext G K) : ChargeSlots C.family where
  length := (P).length
  keep := head sel
  pos := place sel
  spare := spare sel
  atSlot i := siteArms G (arms sel) (atIndex sel i)
  bound m hm := by
    have first := (pos_spec sel ((mem_sites sel _).1 (C.names m hm).2.1).1).1
    have last := (pos_spec sel ((mem_sites sel _).1 (C.names m hm).2.2).1).1
    unfold place LegMove.keptSite
    split <;> assumption
  used m hm := (kept_at C hm (head sel m)).1
  second m hm := (kept_at C hm (head sel m)).2
  head := two_slots sel ctx (Nat.zero_le _)
  last := two_slots sel ctx le_rfl
  inner _ := one_slot sel ctx

theorem range_profile {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) :
    match sel.range with
    | .fullPath D => D=(P).length
    | .fork D b => D=(P).length ∧ ∀ m ∈ C.family.moves, place sel m ≠ b
    | .truncation k l => 0<k ∧ k<l ∧ l≤(P).length := by
  cases sel with
  | full spec =>
    cases branch with
    | none => exact rfl
    | some pair =>
      obtain ⟨b,q⟩ := pair
      refine ⟨rfl,?_⟩
      intro m hm
      obtain ⟨first,last⟩ := avoid_branch C hm (atBranch := rfl)
      have fm := ((mem_sites _ _).1 (C.names m hm).2.1).1
      have lm := ((mem_sites _ _).1 (C.names m hm).2.2).1
      change (N).idxOf (m.keptSite _) ≠ (N).idxOf b
      unfold LegMove.keptSite
      split
      · exact fun eq => first ((List.idxOf_inj fm).1 eq)
      · exact fun eq => last ((List.idxOf_inj lm).1 eq)
  | left e spec => exact ⟨spec.eligible.1,(P).ordered e spec.member,(P).bound e spec.member⟩
  | right e spec =>
    have hi := spec.eligible.1
    have lo := (P).ordered e spec.member
    change 0<(P).length-(P).hi e ∧ (P).length-(P).hi e<(P).length-(P).lo e ∧ (P).length-(P).lo e≤(P).length
    omega

theorem interior {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel)) {i : ℕ}
    (allowed : sel.range.Allows i) : 0 < i ∧ i<(P).length := by
  have r := range_profile C
  cases eq : sel.range with
  | fullPath D =>
    rw [eq] at r allowed
    exact ⟨allowed.1,r ▸ allowed.2⟩
  | fork D b =>
    rw [eq] at r allowed
    exact ⟨allowed.1,r.1 ▸ allowed.2.1⟩
  | truncation k l =>
    rw [eq] at r allowed
    obtain ⟨_,hl,hd⟩ := r
    obtain ⟨start,next⟩ := allowed
    exact ⟨start,by omega⟩

theorem physical_budget {sel : (P).Selection} (C : MoveCatalog G K (sites sel) (arms sel))
    (ctx : TreeContext G K) (d : Subcubic G) (clean : NoGoodRun G K) :
    sel.range.Budget ((slots C ctx).forbidden sel.range).card (ChargeSlots.runs C.family).card := by
  let S := slots C ctx
  have profile := range_profile C
  have run {m : LegMove} (hm : m ∈ ChargeSlots.runs C.family) :=
    run_shape C ctx d clean (mem_filter.1 hm).1 (mem_filter.1 hm).2
  cases eq : sel.range with
  | fullPath D =>
    rw [eq] at profile
    subst D
    apply S.full_budget
    intro m hm
    have shape := run hm
    rw [eq] at shape
    obtain ⟨zero,_⟩ := shape
    change spare sel m = 0 ∨ spare sel m = (P).length
    exact Or.inl (by rw [(places sel m).2,ite_eq_left zero,zero])
  | fork D b =>
    rw [eq] at profile
    obtain ⟨rfl,clear⟩ := profile
    apply S.fork_budget b clear
    intro m hm
    have shape := run hm
    rw [eq] at shape
    change spare sel m=0 ∨ spare sel m=(P).length
    rw [(places sel m).2]
    rcases shape with ⟨zero,_⟩ | ⟨high,last⟩ | ⟨zero,_⟩
    · exact Or.inl (by rw [ite_eq_left zero,zero])
    · exact Or.inr (by rw [ite_eq_right (by omega),last])
    · exact Or.inl (by rw [ite_eq_left zero,zero])
  | truncation k l =>
    rw [eq] at profile
    obtain ⟨start,order,bound⟩ := profile
    have detail {m : LegMove} (hm : m ∈ ChargeSlots.runs C.family) :
        (place sel m=k ∧ spare sel m=l) ∨ (place sel m<k ∧ spare sel m=0) := by
      have shp := run hm
      rw [eq] at shp
      rcases shp with ⟨low,high⟩ | ⟨low,high⟩
      · left
        constructor
        · rw [(places sel m).1,low,ite_eq_right (by omega : k≠0)]
        · rw [(places sel m).2,low,ite_eq_right (by omega : k≠0),high]
      · right
        constructor
        · rw [(places sel m).1,low,ite_eq_left (rfl : 0=0)]
          exact high
        · rw [(places sel m).2,low,ite_eq_left (rfl : 0=0)]
    apply S.trunc_budget start (show k<(P).length by omega)
    · intro m hm
      by_cases same : m.first=m.last
      · have limit := single_shape C ctx.oriented hm same
        rw [eq] at limit
        exact Nat.le_of_lt limit
      · exact (detail (mem_filter.2 ⟨hm,same⟩)).elim (fun h => h.1.le) (fun h => h.1.le)
    · intro m hm
      exact (detail hm).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

end Seven.LegCut
