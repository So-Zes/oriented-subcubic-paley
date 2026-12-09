module

public import Draft.Core.SelectedWordOrder
public import Draft.Core.SelectedPositions

@[expose] public section

/-! # The distinguished run at the start of a truncated word

The normalized indices run from the active leaf. The distinguished
run has an actual removed arm at its first position in either orientation.
-/

namespace Seven.RunIndex.Selection

variable {ι : Type*} {P : RunIndex ι} (sel : P.Selection)

theorem deleted_iff {i : ℕ} (hi : i≤P.length) : sel.deleteSite i ↔ sel.rank i ≤ sel.extent := by
  cases sel with
  | full => exact ⟨fun _ => hi,fun _ => trivial⟩
  | left => exact Iff.rfl
  | right e s =>
    have bound := (P.ordered e s.member).le.trans (P.bound e s.member)
    change P.lo e ≤ i ↔ P.length-i≤P.length-P.lo e
    omega

theorem missed_base {i : ℕ} (hi : i≤P.length) (del : sel.deleteSite i) (off : ¬sel.baseSite i) :
    ∃ k l, sel.range=.truncation k l ∧ k ≤ sel.rank i ∧ sel.rank i≤l := by
  cases sel with
  | full => exact False.elim (off trivial)
  | left e _ =>
    change ¬i<P.lo e at off
    exact ⟨_,_,rfl,Nat.le_of_not_gt off,del⟩
  | right e s =>
    have bound := P.bound e s.member
    change ¬P.hi e < i at off
    change P.lo e ≤ i at del
    refine ⟨_,_,rfl,?_,?_⟩ <;> dsimp only [rank] <;> omega

theorem short_range (short : sel.extent<P.length) :
    ∃ k, sel.range=.truncation k sel.extent := by
  cases sel with
  | full => exact False.elim ((Nat.lt_irrefl _) short)
  | left | right => exact ⟨_,rfl⟩

theorem anchor_start {k l : ℕ} (shape : sel.range=.truncation k l) :
    0<k ∧ k<l ∧ l≤P.length ∧ ∃ e, sel.anchor=some e ∧
      (sel.rank (P.lo e)=k ∨ sel.rank (P.hi e)=k) := by
  cases sel with
  | full =>
    cases h : P.branch <;> simp only [range,h] at shape <;> contradiction
  | left e s =>
    obtain ⟨rfl,rfl⟩ := PinRange.truncation.inj shape
    exact ⟨s.eligible.1,P.ordered e s.member,P.bound e s.member,e,rfl,Or.inl rfl⟩
  | right e s =>
    obtain ⟨rfl,rfl⟩ := PinRange.truncation.inj shape
    have bd := s.eligible.1
    have ord := P.ordered e s.member
    exact ⟨by omega,by omega,Nat.sub_le ..,e,rfl,Or.inr rfl⟩

end Seven.RunIndex.Selection

namespace Seven.RunIndex.Selection

variable {ι : Type*} {P : RunIndex ι} (s : P.Selection) {k l : ℕ}

theorem truncation_extent (shape : s.range=.truncation k l) : s.extent=l := by
  cases s with
  | full => cases h : P.branch <;> simp only [range,h] at shape <;> contradiction
  | left | right => exact (PinRange.truncation.inj shape).2

theorem base_before {i : ℕ} (bound : i≤P.length) (shape : s.range=.truncation k l) (base : s.baseSite i) :
    s.rank i<k := by
  cases s with
  | full => cases h : P.branch <;> simp only [range,h] at shape <;> contradiction
  | left e spec =>
    obtain ⟨rfl,rfl⟩ := PinRange.truncation.inj shape
    exact base
  | right e spec =>
    obtain ⟨rfl,rfl⟩ := PinRange.truncation.inj shape
    change P.hi e < i at base
    change P.length-i<P.length-P.hi e
    omega

theorem anchor_bounds {e : ι} (shape : s.range=.truncation k l) (key : s.anchor=some e) :
    (s.rank (P.lo e)=k ∧ s.rank (P.hi e)=l) ∨ (s.rank (P.lo e)=l ∧ s.rank (P.hi e)=k) := by
  cases s with
  | full => contradiction
  | left n spec =>
    obtain rfl := Option.some.inj key
    exact Or.inl (PinRange.truncation.inj shape)
  | right n spec =>
    obtain rfl := Option.some.inj key
    exact Or.inr (PinRange.truncation.inj shape).symm

end Seven.RunIndex.Selection

namespace Seven.LegCut

open Finset

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {br : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid br} {girth : Girth5 G} {sel : (legs.runIndex girth).Selection}
local notation "N" => u :: (mid ++ [w])

theorem start_arm {k l : ℕ} (shape : sel.range=.truncation k l) :
    ∃ a ∈ arms sel, Nb G (atIndex sel k) a := by
  obtain ⟨_,_,_,e,anchor,whereAt⟩ := sel.anchor_start shape
  obtain ⟨_,a,b⟩ := mem_filter.1 (show e ∈ legPairs G K N from (sel.anchor_spec anchor).1)
  have chosen {z : ℕ} (visible : z ∈ legArms G K N) (end' : z=e.1 ∨ z=e.2)
      (atK : sel.rank (armPosition G N z)=k) : ∃ a ∈ arms sel, Nb G (atIndex sel k) a := by
    obtain ⟨on,near⟩ := armOwner_spec visible
    have site : atIndex sel k=armOwner G N z := by
      rw [← atK]
      exact (pos_spec sel on).2
    exact ⟨z,(mem_arms sel _).2 ⟨visible,Or.inr ⟨e,anchor,end'⟩⟩,by rw [site]; exact near.symm⟩
  change sel.rank (min (armPosition G N e.1) (armPosition G N e.2))=k ∨
    sel.rank (max (armPosition G N e.1) (armPosition G N e.2))=k at whereAt
  rcases le_total (armPosition G N e.1) (armPosition G N e.2) with ord | ord
  · rw [min_eq_left ord,max_eq_right ord] at whereAt
    exact whereAt.elim (chosen a (Or.inl rfl)) (chosen b (Or.inr rfl))
  · rw [min_eq_right ord,max_eq_left ord] at whereAt
    exact whereAt.elim (chosen b (Or.inr rfl)) (chosen a (Or.inl rfl))

end Seven.LegCut
