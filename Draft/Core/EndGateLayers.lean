module

public import Draft.Core.EndGateDigits

@[expose] public section

/-!
# Factoring the two independent limbs at the hubs

Once the hub labels are fixed, each marked limb can be projected onto
its own free vertex. Passing through the two joining arcs projects one
limb forwards and the other backwards.
-/

namespace Seven.EndGate
open SquareMasks

open Compute

private theorem any_bit (f : Label → ℕ) (j : ℕ) :
    (Compute.any7 f).testBit j = true ↔ ∃ x, (f x).testBit j = true := SquareMasks.any7_bit f j

private theorem guard_bit (flag : Bool) (m n : ℕ) :
    (Compute.guarded flag m).testBit n = true ↔ flag = true ∧ m.testBit n = true :=
  SquareMasks.guarded_bit flag m n

private theorem near_bit' : ∀ (s : Bool) (u v : Label), (Compute.near s u).testBit v.val = true ↔ incident s u v := by
  decide +kernel

@[simp] theorem tab3_apply {n m l} (f : Fin n → Fin m → Fin l → ℕ) (i j k) :
    tab3 f i j k = f i j k := by simp [tab3]

def Connect : Option Bool → Label → Label → Prop
  | none, a, b => a=b
  | some s, a, b => incident s a b

theorem project_bit (passing : Option Bool) (u : Label) (f : Label → ℕ) (j : ℕ) :
    (project passing u f).testBit j = true ↔ ∃ v, Connect passing v u ∧ (f v).testBit j = true := by
  cases passing with
  | none => simp [project,Connect]
  | some s => simp only [project,any_bit,guard_bit,near_bit',Connect]

def LegFits (e : Fin 6 → Elem) (i j : Fin 6) (back : Bool) (passing : Option Bool) (x y u : Label) :=
  ∃ a, Connect passing a u ∧ (e i).Side (!back) x a ∧ (e j).Side back a y

theorem leg_bit {col : EdgeLib} {e : Fin 6 → Elem} {n : ℕ}
    (hc : ∀ i x y, (col i x y).testBit n = true ↔ (e i).Fits x y)
    (i j : Fin 6) (back : Bool) (passing : Option Bool) (x y u : Label) :
    (leg col i j back passing x y u).testBit n = true ↔ LegFits e i j back passing x y u := by
  have orient (p : Fin 6) (s : Bool) (a b : Label) :
      (side col p s a b).testBit n = true ↔ (e p).Side s a b := by
    cases s <;> apply hc
  simp only [leg,tab3_apply,project_bit,Nat.testBit_and,Bool.and_eq_true,orient,LegFits]

abbrev Mode.last (mode : Mode) (k : Kind) : ℕ := Compute.last mode (k == .beta)

def Mode.extra (mode : Mode) (k : Kind) (s : Bool) (v : Label) : ℕ :=
  if mode.last k = 14 then markCode s v else 0

theorem Mode.extra_lt (mode : Mode) (k : Kind) (s : Bool) (v : Label) :
    mode.extra k s v < mode.last k := by
  cases mode with
  | plain => cases k <;> first | exact markCode_lt s v | exact Nat.zero_lt_one
  | triple => exact Nat.zero_lt_one
  | sew m f => cases m <;> first | exact markCode_lt s v | exact Nat.zero_lt_one

def Mode.Attach (mode : Mode) (k : Kind) (s : Bool) (v z t : Label) : Prop :=
  match mode with
  | .plain => Tip k s v z
  | .triple => z=t
  | .sew mark forward => (if mark then Elem.mark s v else Elem.direct).Side forward z t

theorem lastLeg_beta_bit {mode : Mode} {w : Fin 6 → Fin 3} {e : Fin 6 → Elem}
    (widths : ∀ i, (e i).cost=w i) (s : Bool) (v : Label) {col : EdgeLib}
    (hc : ∀ i x y, (col i x y).testBit
      (Slice.enc (rad w (mode.last .beta)) (digits e (mode.extra .beta s v))) = true ↔ (e i).Fits x y)
    (x y t : Label) :
    (lastLeg mode true w col x y t).testBit
      (Slice.enc (rad w (mode.last .beta)) (digits e (mode.extra .beta s v))) = true ↔
      ∃ z, Closing .beta e x y z ∧ mode.Attach .beta s v z t := by
  cases mode with
  | plain =>
    simp only [lastLeg,ite_true,any_bit,Nat.testBit_and,Bool.and_eq_true,hc,Mode.Attach,Closing,Tip]
    exact exists_congr fun z => and_congr_right fun _ => tipCol_bit widths s v z
  | triple =>
    simp only [lastLeg,ite_true,Nat.testBit_and,Bool.and_eq_true,hc,Closing,Mode.Attach,exists_eq_right]
  | sew mark forward =>
    cases mark <;> cases forward
    all_goals simp only [lastLeg,ite_true,any_bit,Nat.testBit_and,Bool.and_eq_true,hc,guard_bit,near_bit',
      Mode.Attach,Closing,Bool.false_eq_true,ite_false,Elem.Side,Elem.Fits,incident_false,incident_true]
    all_goals first
    | exact exists_congr fun z => and_comm
    | exact exists_congr fun z => and_congr_right fun _ => seamCol_bit widths s v _ _

end Seven.EndGate
