module

public import Draft.Core.GateSingleRequests

@[expose] public section

/-! # Interpreting a table of single directed or inequality requests -/

namespace Seven.GateTable

open Finset

inductive SinglePlan where
  | empty
  | arc (a b : ℕ)
  | different (a b : ℕ)

namespace SinglePlan

def unpack (n : ℕ) : SinglePlan :=
  if n=0 then .empty else
    let u := (n-1)/2
    if n%2=1 then .arc (u%16) (u/16) else .different (u%16) (u/16)

private instance {V : Type*} [DecidableEq V] (A : Finset (V × V)) (u v : V) : Decidable (Nb A u v) := by
  unfold Nb
  infer_instance

def adjacent {V : Type*} [DecidableEq V] (A : Finset (V × V)) (u v : V) : Bool :=
  decide (Nb A u v)

theorem adjacent_sound {V : Type*} [DecidableEq V] {A : Finset (V × V)} {u v : V}
    (good : adjacent A u v=true) : Nb A u v := of_decide_eq_true good

def close {V : Type*} [DecidableEq V] (A : Finset (V × V)) (u v : V) : Bool :=
  decide (Nb A u v ∨ (u≠v ∧ ∃ z ∈ supp A, Nb A u z ∧ Nb A z v))

theorem close_sound {V : Type*} [DecidableEq V] {A : Finset (V × V)} {u v : V}
    (good : close A u v=true) : WithinTwo A u v := by
  rcases of_decide_eq_true good with edge | ⟨ne,z,_,first,last⟩
  · exact .edge edge
  · exact .two ne z first last

def holds (P : Stencil) (bad : List ℕ) (s : ℕ) (p : SinglePlan) : Bool :=
  let n := (portList P.kinds).length
  let A := skeleton P.edges.toFinset P.state
  if bad.any (signatureFits P.kinds s) then
    match p with
    | .empty => false
    | .arc i j => if hi : i < n then if hj : j < n then
        let a := Slot.port (ks:=P.kinds) ⟨i,hi⟩
        let b := Slot.port (ks:=P.kinds) ⟨j,hj⟩
        decide (Nb A (a.neighbour P) (b.neighbour P)) && shortCheck P.kinds bad s a b
      else false else false
    | .different i j => if hi : i < n then if hj : j < n then
        let a : Slot P.kinds := ⟨i,hi⟩
        let b : Slot P.kinds := ⟨j,hj⟩
        close A (a.port.neighbour P) (b.port.neighbour P) && equalityCheck bad s a b
      else false else false
  else true

theorem reads {P : Stencil} {bad : List ℕ} {s : ℕ} {p : SinglePlan}
    (check : holds P bad s p=true) (live : ∃ w ∈ bad, signatureFits P.kinds s w=true) :
    SingleRequest P bad s := by
  have hit : bad.any (signatureFits P.kinds s)=true := List.any_eq_true.2 live
  unfold holds at check
  dsimp only at check
  rw [ite_eq_left hit] at check
  cases p with
  | empty => contradiction
  | arc i j =>
    by_cases hi : i < (portList P.kinds).length
    · by_cases hj : j < (portList P.kinds).length
      · let a : Slot P.kinds := ⟨i,hi⟩
        let b : Slot P.kinds := ⟨j,hj⟩
        simp only [dite_eq_left hi,dite_eq_left hj,Bool.and_eq_true,decide_eq_true_eq] at check
        exact .basic (.short a.port b.port a.proper b.proper check.1 check.2)
      · simp [hj] at check
    · simp [hi] at check
  | different i j =>
    by_cases hi : i < (portList P.kinds).length
    · by_cases hj : j < (portList P.kinds).length
      · simp only [dite_eq_left hi,dite_eq_left hj,Bool.and_eq_true] at check
        exact .different _ _ (close_sound check.1) check.2
      · simp [hj] at check
    · simp [hi] at check

theorem bank {P : Stencil} {bad : List ℕ} (cover : Covers P.kinds P.rules bad) (rows : List ℕ)
    (table : ∀ s : Fin (2^P.ports.length), holds P bad s (unpack (rows.getD s.val 0))=true) : P.NamedBank :=
  Stencil.NamedBank.single cover fun s => reads (table s)

end SinglePlan
end Seven.GateTable
