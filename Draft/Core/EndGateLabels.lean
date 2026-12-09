module

public import Draft.Core.SquareMasks
public import Draft.Core.GatePieces

@[expose] public section

/-!
# Boundary relations on a tight end of a chain

The arguments of an element are the tail and head of the reduced arc.
A mark or run restores a path in the opposite direction. Number the
four sides by following each free vertex from the first hub to the second.
The fifth and sixth slots give the directed closing arc or path.
-/

namespace Seven.EndGate
open SquareMasks

abbrev Label := Fin 7
inductive Elem where
  | direct
  | mark (sense : Bool) (w : Label)
  | run (u v : Label)
  deriving DecidableEq

namespace Elem

def cost : Elem → Fin 3
  | .direct => 0
  | .mark .. => 1
  | .run .. => 2

def Fits (e : Elem) (tail head : Label) : Prop :=
  match e with
  | .direct => paley tail head
  | .mark sign w => ∃ a, paley head a ∧ paley a tail ∧ incident sign a w
  | .run u v => ∃ a b, paley head a ∧ paley a b ∧ paley b tail ∧ paley a u ∧ paley v b

instance (e : Elem) (x y : Label) : Decidable (e.Fits x y) := by cases e <;> unfold Fits <;> infer_instance

def Side (e : Elem) (forward : Bool) (x y : Label) := if forward then e.Fits x y else e.Fits y x

def shift (e : Elem) (k : Label) : Elem :=
  match e with
  | .direct => .direct
  | .mark s w => .mark s (w+k)
  | .run u v => .run (u+k) (v+k)

theorem cost_shift (e : Elem) (k : Label) : (e.shift k).cost = e.cost := by cases e <;> rfl

theorem Fits.shift {x y : Label} {e : Elem} (h : e.Fits x y) (k : Label) : (e.shift k).Fits (x+k) (y+k) := by
  have arc {a b : Label} (edge : paley a b) := (incident_translate true a b k).2 edge
  cases e with
  | direct => exact arc h
  | mark s w =>
    obtain ⟨a,ha,hb,hw⟩ := h
    exact ⟨a+k,arc ha,arc hb,(incident_translate s a w k).2 hw⟩
  | run u v =>
    obtain ⟨a,b,first,middle,last,h₁,h₂⟩ := h
    exact ⟨a+k,b+k,arc first,arc middle,arc last,arc h₁,arc h₂⟩

theorem Side.shift {x y : Label} {e : Elem} {s : Bool} (h : e.Side s x y) (k : Label) :
    (e.shift k).Side s (x+k) (y+k) := by cases s <;> exact Fits.shift h k

end Elem

inductive Kind where
  | alpha | beta
  deriving DecidableEq

def Closing (k : Kind) (e : Fin 6 → Elem) (x y z : Label) : Prop :=
  match k with
  | .alpha => (e 4).Fits x y
  | .beta => (e 4).Fits x z ∧ (e 5).Fits z y

def End (k : Kind) (back : Bool) (e : Fin 6 → Elem) (a b z : Label) : Prop :=
  ∃ x y, (e 0).Side (!back) x a ∧ (e 1).Side back a y ∧
    (e 2).Side (!back) x b ∧ (e 3).Side back b y ∧ Closing k e x y z

def Tip (k : Kind) (s : Bool) (w z : Label) : Prop :=
  match k with
  | .alpha => True
  | .beta => incident s z w

def PairRel (k : Kind) (back : Bool) (e : Fin 6 → Elem) (s : Bool) (w a b : Label) :=
  ∃ z, End k back e a b z ∧ Tip k s w z

theorem End.shift {k : Kind} {b : Bool} {e : Fin 6 → Elem} {u v z : Label}
    (h : End k b e u v z) (d : Label) : End k b (fun i => (e i).shift d) (u+d) (v+d) (z+d) := by
  obtain ⟨x,y,xu,uy,xv,vy,last⟩ := h
  refine ⟨x+d,y+d,xu.shift d,uy.shift d,xv.shift d,vy.shift d,?_⟩
  cases k with
  | alpha => exact Elem.Fits.shift last d
  | beta => exact ⟨Elem.Fits.shift last.1 d,Elem.Fits.shift last.2 d⟩

theorem PairRel.shift {k : Kind} {back s : Bool} {e : Fin 6 → Elem} {w u v : Label}
    (h : PairRel k back e s w u v) (d : Label) :
    PairRel k back (fun i => (e i).shift d) s (w+d) (u+d) (v+d) := by
  obtain ⟨z,ok,last⟩ := h
  refine ⟨z+d,ok.shift d,?_⟩
  cases k with
  | alpha => trivial
  | beta => exact (incident_translate s z w d).2 last

/-- Classification of the tight six widths, following the original order of the two limbs. -/
def Tight (k : Kind) (d : Fin 6 → Fin 3) : Prop :=
  let p := 2+(d 0).val+(d 1).val
  let q := 2+(d 2).val+(d 3).val
  let r := if k = .beta then 2+(d 4).val+(d 5).val else 1+(d 4).val
  let runs := (List.finRange 6).countP fun i => d i == 2
  let marks := (List.finRange 6).countP fun i => d i == 1 && (k == .beta || i.val < 4)
  (k = .alpha → d 5 = 0) ∧ 5 ≤ p+q ∧ 5 ≤ p+r ∧ 5 ≤ q+r ∧
    ¬ (p+q=5 ∧ p+r=5) ∧ ¬ (p+q=5 ∧ q+r=5) ∧ ¬ (p+r=5 ∧ q+r=5) ∧
    ((runs=0 ∧ marks=3) ∨ (runs=1 ∧ marks=1))

instance (k : Kind) (d : Fin 6 → Fin 3) : Decidable (Tight k d) := by unfold Tight; infer_instance

end Seven.EndGate
