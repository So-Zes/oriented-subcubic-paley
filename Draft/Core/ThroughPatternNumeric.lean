module

public import Std

@[expose] public section

/-! Finite contact masks for the four- and six-port through frames. -/

namespace Seven.Through.Frame.Pattern

abbrev Request := Fin 6 × Fin 5

def portDigit (code : Nat) : Nat → Nat
  | 0 => code % 16
  | j+1 => portDigit (code/16) j

def column (slot digit : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (if portDigit c slot = digit then 1 else 0) + 2 * column slot digit cs

abbrev Chart := Array (Array Nat)

def Chart.atPort (t : Chart) (r : Request) : Nat := (t[r.1.val]!)[r.2.val]!

def Chart.Agrees (t : Chart) (codes : List Nat) : Prop :=
  ∀ (j : Fin 6) (d : Fin 5), t.atPort (j,d) = column j.val (9+d.val) codes

instance (t : Chart) (codes : List Nat) : Decidable (t.Agrees codes) :=
  inferInstanceAs (Decidable (∀ (j : Fin 6) (d : Fin 5), t.atPort (j,d) = column j.val (9+d.val) codes))

def intersection (top : Nat) (t : Chart) : List Request → Nat
  | [] => top
  | r :: rs => t.atPort r &&& intersection top t rs

def edge (xs : List Nat) (r : Request) : Nat :=
  match xs[r.1.val]? with
  | none => 0
  | some x => 2 ^ (16*x + (9+r.2.val))

def required (xs : List Nat) : List Request → Nat
  | [] => 0
  | r :: rs => edge xs r ||| required xs rs

structure Rule where
  key : Nat
  ports : List Request

def Rule.area (r : Rule) (keys : Nat → Nat) (count fixed top : Nat) (xs : List Nat) (t : Chart) : Nat :=
  if decide (r.key < count) && ((keys r.key &&& (fixed ||| required xs r.ports)) == keys r.key) then
    intersection top t r.ports
  else 0

def cover (rules : List Rule) (keys : Nat → Nat) (count fixed top : Nat) (xs : List Nat) (t : Chart) : Nat :=
  rules.foldr (fun r tail => tail ||| r.area keys count fixed top xs t) 0

end Seven.Through.Frame.Pattern
