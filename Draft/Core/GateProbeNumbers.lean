module

public import Draft.Core.GatePrintedModels

@[expose] public section

/-! # Numbered short cycles and pairs of pentagons in a partial gate stencil -/

namespace Seven.GateProbe

abbrev Edge := Nat × Nat

def digit (guard i : Nat) := (guard >>> (2*i)) &&& 3

def site (walk i : Nat) := (walk >>> (2+5*i)) &&& 31

def wires (e : Edge) (i : Nat) : Nat → List Edge
  | 1 => [(e.1,e.2)]
  | 2 => [(e.2,8+2*i),(8+2*i,e.1)]
  | 3 => [(e.2,8+2*i),(8+2*i,9+2*i),(9+2*i,e.1)]
  | _ => []

def fragment (es : List Edge) (guard : Nat) :=
  (List.finRange es.length).flatMap fun i => wires es[i.val] i.val (digit guard i.val)

def Near (es : List Edge) (x y : Nat) : Prop := (x,y) ∈ es ∨ (y,x) ∈ es

instance (es : List Edge) (x y : Nat) : Decidable (Near es x y) := by
  unfold Near
  infer_instance

def Five (es : List Edge) (x a b c y : Nat) : Prop :=
  [x,a,b,c,y].Nodup ∧ Near es x a ∧ Near es a b ∧ Near es b c ∧ Near es c y

instance (es : List Edge) (x a b c y : Nat) : Decidable (Five es x a b c y) := by
  unfold Five
  infer_instance

def Shape (es : List Edge) (walk : Nat) : Prop :=
  let v := site walk
  match walk%4 with
  | 0 => Near es (v 0) (v 1) ∧ Near es (v 1) (v 2) ∧ Near es (v 0) (v 2)
  | 1 => v 0 ≠ v 2 ∧ v 1 ≠ v 3 ∧ Near es (v 0) (v 1) ∧ Near es (v 1) (v 2) ∧
      Near es (v 2) (v 3) ∧ Near es (v 3) (v 0)
  | _ => Near es (v 0) (v 1) ∧ Five es (v 0) (v 2) (v 3) (v 4) (v 1) ∧
      Five es (v 0) (v 5) (v 6) (v 7) (v 1) ∧ ¬ (v 2=v 5 ∧ v 3=v 6 ∧ v 4=v 7)

instance (es : List Edge) (walk : Nat) : Decidable (Shape es walk) := by
  unfold Shape
  dsimp only
  split <;> infer_instance

def Valid (es : List Edge) (r : Nat × Nat) : Prop :=
  (∀ i : Fin 8, site r.2 i < 8+2*es.length) ∧ Shape (fragment es r.1) r.2

instance (es : List Edge) (r : Nat × Nat) : Decidable (Valid es r) := by
  unfold Valid
  infer_instance

def checked (j : Nat) (rs : List (Nat × Nat)) : Bool :=
  rs.all fun r => decide (Valid GateBits.models[j]!.arcs r)

theorem checked_append (j : Nat) {xs ys : List (Nat × Nat)}
    (left : checked j xs=true) (right : checked j ys=true) : checked j (xs++ys)=true := by
  exact List.all_eq_true.2 fun r hr => (List.mem_append.1 hr).elim
    (fun h => List.all_eq_true.1 left r h) (fun h => List.all_eq_true.1 right r h)

theorem checked_take_drop (j n : Nat) {xs : List (Nat × Nat)}
    (left : checked j (xs.take n)=true) (right : checked j (xs.drop n)=true) : checked j xs=true := by
  simpa only [List.take_append_drop] using checked_append j left right

end Seven.GateProbe
