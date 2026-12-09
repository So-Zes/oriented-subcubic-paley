module

public import Draft.Core.EndGateLabels
public import Draft.Core.EndGateCompute

@[expose] public section

/-!
# Mixed-radix inputs of an end

A mark digit records the direction and the exterior colour. The two
exterior colours of a run are ordered from the head of the deleted arc
towards the tail. The last digit is reserved for a tip or seam.
-/

namespace Seven.EndGate
open SquareMasks

open Compute

def Elem.code : Elem → ℕ
  | .direct => 0
  | .mark s w => markCode s w
  | .run u v => 7*u.val+v.val

theorem markCode_lt (s : Bool) (v : Label) : markCode s v < 14 := by
  cases s <;> unfold markCode <;> simp <;> omega

theorem Elem.code_lt (e : Elem) : e.code < arity e.cost := by
  cases e with
  | direct => decide
  | mark s w => exact markCode_lt s w
  | run u v => change 7*u.val+v.val < 49; omega

def digits (e : Fin 6 → Elem) (t j : ℕ) : ℕ := if h : j<6 then (e ⟨j,h⟩).code else t

theorem digits_ok {w : Fin 6 → Fin 3} {e : Fin 6 → Elem} {last t : ℕ}
    (widths : ∀ i, (e i).cost=w i) (hl : t<last) : Slice.Ok (rad w last) (digits e t) := by
  have h (i : Fin 6) : (e i).code < arity (w i) := widths i ▸ (e i).code_lt
  intro j hj
  change j<7 at hj
  interval_cases j <;> first | exact h _ | exact hl

private theorem direct_check : ∀ x y : Label,
    (primitive 0 x y).testBit 0 = true ↔ Elem.direct.Fits x y := by decide +kernel

private theorem mark_check : ∀ (s : Bool) (w x y : Label),
    (primitive 1 x y).testBit (markCode s w) = true ↔ (Elem.mark s w).Fits x y := by decide +kernel

private theorem run_check : ∀ (u v x y : Label),
    (primitive 2 x y).testBit (7*u.val+v.val) = true ↔ (Elem.run u v).Fits x y := by decide +kernel

theorem primitive_bit (e : Elem) (x y : Label) :
    (primitive e.cost x y).testBit e.code = true ↔ e.Fits x y := by
  cases e with
  | direct => exact direct_check x y
  | mark s w => exact mark_check s w x y
  | run u v => exact run_check u v x y

theorem edgeCol_bit {w : Fin 6 → Fin 3} {e : Fin 6 → Elem} {last t : ℕ}
    (widths : ∀ i, (e i).cost=w i) (hl : t<last) (i : Fin 6) (x y : Label) :
    (edgeCol w last i x y).testBit (Slice.enc (rad w last) (digits e t)) = true ↔ (e i).Fits x y := by
  unfold edgeCol
  rw [Slice.dig_bit _ (digits_ok widths hl) (show i.val<(rad w last).length by change i.val<7; omega)]
  simpa only [digits,dite_eq_left i.isLt,←widths i] using primitive_bit (e i) x y

private theorem tip_check : ∀ (s : Bool) (v z : Label),
    (Compute.near false z ||| (Compute.near true z <<< 7)).testBit (markCode s v) = true ↔ incident s z v := by decide +kernel

theorem tipCol_bit {w : Fin 6 → Fin 3} {e : Fin 6 → Elem} (widths : ∀ i, (e i).cost=w i)
    (s : Bool) (v z : Label) :
    (tipCol w z).testBit (Slice.enc (rad w 14) (digits e (markCode s v))) = true ↔ incident s z v := by
  unfold tipCol
  rw [Slice.dig_bit _ (digits_ok widths (markCode_lt s v)) (show 6<(rad w 14).length by change 6<7; decide)]
  exact tip_check s v z

theorem seamCol_bit {w : Fin 6 → Fin 3} {e : Fin 6 → Elem} (widths : ∀ i, (e i).cost=w i)
    (s : Bool) (v x y : Label) :
    (seamCol w x y).testBit (Slice.enc (rad w 14) (digits e (markCode s v))) = true ↔
      (Elem.mark s v).Fits x y := by
  unfold seamCol
  rw [Slice.dig_bit _ (digits_ok widths (markCode_lt s v)) (show 6<(rad w 14).length by change 6<7; decide)]
  exact mark_check s v x y

end Seven.EndGate
