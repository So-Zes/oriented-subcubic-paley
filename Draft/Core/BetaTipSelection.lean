module

public import Draft.Core.BetaChecks

@[expose] public section

/-! The six-bit witnesses for the two ways a square can meet the beta tips. -/

namespace Seven.BetaChart

namespace TipSelection

def index (left first x : Bool) (a : Fin 7) : Nat :=
  (if left then 28 else 0) + (if first then 14 else 0) + (if x then 7 else 0) + a.val

private def atSlot (code n : Nat) := (code >>> (6*n))%64

def zAt (code n : Nat) : Fin 7 := Fin.ofNat 7 (atSlot code n / 7)

def wAt (code n : Nat) : Fin 7 := Fin.ofNat 7 (atSlot code n)

def dual (s : Bool) : Nat := if s then 57 else 56

end TipSelection

open TipSelection

def Key.oneTipSelected (e : Key) (p q : Bool) (code : Nat) : Prop :=
  ∀ (left first x : Bool) (a : Fin 7),
    let n := index left first x a
    let z := zAt code n
    let w := wAt code n
    incident x (sel (!first) z w) a ∧
      (if left then e.rhs (sel first z w) else e.lhs (sel first z w)) &&& row p q z w ≠ 0

instance (e : Key) (p q : Bool) (code : Nat) : Decidable (e.oneTipSelected p q code) := by
  unfold Key.oneTipSelected
  infer_instance

def Key.twoTipsSelected (e : Key) (p q : Bool) (code : Nat) : Prop :=
  ∀ s : Bool,
    let w := wAt code (dual s)
    (if s then e.rhs w else e.lhs w) &&& row p q 0 w ≠ 0

instance (e : Key) (p q : Bool) (code : Nat) : Decidable (e.twoTipsSelected p q code) := by
  unfold Key.twoTipsSelected
  infer_instance

def Key.tipSelected (e : Key) (p q : Bool) (code : Nat) : Prop :=
  e.oneTipSelected p q code ∧ e.twoTipsSelected p q code

instance (e : Key) (p q : Bool) (code : Nat) : Decidable (e.tipSelected p q code) := by
  unfold Key.tipSelected
  infer_instance

end Seven.BetaChart
