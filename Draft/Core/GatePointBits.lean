module

public import Draft.Core.GateDigits

@[expose] public section

/-! # Numerical checks for the single request assigned to an exceptional boundary word -/

namespace Seven.GateTable.PointBits

inductive Digit where
  | zero
  | low (j : Nat)
  | high (j : Nat)
deriving DecidableEq

inductive Action where
  | empty
  | directed (a b : Digit)
  | different (a b : Digit)
deriving DecidableEq

instance : Inhabited Action := ⟨.empty⟩

structure Chart where
  kinds : List Kind
  bases : List Nat
  action : Array Action
deriving DecidableEq

def Digit.read (rad : List Nat) (w : Nat) : Digit → Nat
  | .zero => 0
  | .low j => fetch rad w j % 7
  | .high j => fetch rad w j / 7

def Chart.key (T : Chart) (w : Nat) : Nat :=
  ((List.range T.kinds.length).map fun j =>
    if T.kinds[j]?=some .run then 0 else
      let d := fetch T.bases w j
      if (if j=0 then d==1 else decide (7≤d)) then 2^j else 0).sum

def Action.denies (rad : List Nat) (w : Nat) : Action → Bool
  | .empty => false
  | .directed a b => !Slice.arcT.testBit (7*a.read rad w+b.read rad w)
  | .different a b => a.read rad w==b.read rad w

def Chart.checked (T : Chart) (bad : List Nat) : Bool :=
  bad.all fun w => (T.action[T.key w]!).denies T.bases w

theorem Chart.checked_append (T : Chart) {u v : List Nat} (left : T.checked u=true)
    (right : T.checked v=true) : T.checked (u++v)=true := by
  exact List.all_eq_true.2 fun w hw => (List.mem_append.1 hw).elim
    (fun h => List.all_eq_true.1 left w h) (fun h => List.all_eq_true.1 right w h)

end Seven.GateTable.PointBits
