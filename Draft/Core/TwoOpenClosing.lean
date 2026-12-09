module

public import Draft.Core.TwoOpenWords

@[expose] public section

/-! # Closing a short run while its companion stays open

When the second starting arm remains, its anchor is translated to zero.
The old branch-site colour is therefore recovered by adding its anchor.
-/

variable {scalarRows : Seven.OneOpen.State → ℕ}

namespace Seven.TwoOpen

open Finset CleanWindow PathWord

def CanClose (a r x : PathWord.Colour) : Prop := ∃ b, paley a b ∧ paley b r ∧ paley x b

open scoped Classical

noncomputable def afterOne (U : Front) (c : PathWord.Colour) (which : Bool) (r : PathWord.Colour) : OneOpen.Front :=
  fun j => spread true (univ.filter (fun z =>
    if which then ∃ i, z+c ∈ U (pair i j) ∧ CanClose (OneOpen.arm i) r (z+c)
    else ∃ i, z ∈ U (pair j i) ∧ CanClose (c+OneOpen.arm i) r z))

private theorem closure_index : ∀ (choice : Bool) (j : OneOpen.Slot), ∃ k : Fin 6,
    fromFirst k=choice ∧ third k=j := by decide +kernel

theorem close_one [OneOpen.Tables scalarRows] [TwoOpen.Tables scalarRows] {g : Family} (family : isE g=false) {p : Bool} {U : Front} (current : Covered g false p U)
    (which : Bool) {r : PathWord.Colour} (edge : paley r (if which then 0 else origin g)) :
    OneOpen.Covered true false (afterOne U (origin g) which r) := by
  obtain ⟨i,sideI,_,front⟩ := current
  obtain ⟨a,originR⟩ := read_delta _ r edge
  obtain ⟨choice,w,k⟩ := closure_index which a
  obtain ⟨j,checked⟩ := Tables.b_one family i sideI choice
  rw [w,k,←originR] at checked
  obtain ⟨sg,flag,rows⟩ := OneOpen.read checked
  refine ⟨j,sg,flag,?_⟩
  intro z x hx
  have hit := rows z x hx
  cases which with
  | false =>
    simp only [oneEnds,Bool.false_eq_true,ite_false,OneOpen.bit_sweep] at hit
    obtain ⟨y,mid,arc⟩ := hit
    obtain ⟨a,_,valid⟩ := (bit_any ..).1 mid
    obtain ⟨atFront,steps⟩ := bit_meet.1 valid
    apply mem_spread.2 ⟨y,mem_filter.2 ⟨mem_univ _,?_⟩,arc⟩
    exact ⟨a,front _ _ atFront,bit_runEnd.1 steps⟩
  | true =>
    simp only [oneEnds,ite_true,OneOpen.bit_sweep,bit_translated] at hit
    obtain ⟨y,mid,arc⟩ := hit
    obtain ⟨a,_,valid⟩ := (bit_any ..).1 mid
    obtain ⟨atFront,steps⟩ := bit_meet.1 valid
    apply mem_spread.2 ⟨y,mem_filter.2 ⟨mem_univ _,?_⟩,arc⟩
    exact ⟨a,front _ _ atFront,bit_runEnd.1 steps⟩

end Seven.TwoOpen
