module

public import Draft.Core.EndGateLayers

@[expose] public section

/-!
# Verifying a complete end row

For fixed hub colours the two limb masks and the closing mask are
independent. Their intersection is exactly the set of exterior digits
admitted by this choice. Taking the union over hub colours supplies
all candidates to the cardinality test.
-/

namespace Seven.EndGate
open SquareMasks

open Compute

def Serves (mode : Mode) (k : Kind) (back : Bool) (passing : Option Bool) (e : Fin 6 → Elem)
    (s : Bool) (v t a' b' : Label) : Prop :=
  ∃ a b z, End k back e a b z ∧ Connect passing a a' ∧
    Connect (reversePass passing) b b' ∧ mode.Attach k s v z t

theorem columns_sound {mode : Mode} {k : Kind} (shape : k=.alpha → mode=.plain)
    {w : Fin 6 → Fin 3} {e : Fin 6 → Elem} (widths : ∀ i, (e i).cost=w i) (back : Bool) (passing : Option Bool)
    (s : Bool) (v t a' b' : Label)
    (hit : (columns mode (k == .beta) back passing w t a' b').testBit
      (Slice.enc (rad w (mode.last k)) (digits e (mode.extra k s v))) = true) :
    Serves mode k back passing e s v t a' b' := by
  let n := Slice.enc (rad w (mode.last k)) (digits e (mode.extra k s v))
  let col := tab3 (edgeCol w (mode.last k))
  have hc (i x y) : (col i x y).testBit n = true ↔ (e i).Fits x y := by
    rw [show col i x y=edgeCol w (mode.last k) i x y from tab3_apply ..]
    exact edgeCol_bit widths (mode.extra_lt k s v) i x y
  change (SquareMasks.any7 fun x => SquareMasks.any7 fun y => leg col 0 1 back passing x y a' &&&
    (leg col 2 3 back (reversePass passing) x y b' &&& tab3 (lastLeg mode (k == .beta) w col) x y t)).testBit n = true at hit
  simp only [SquareMasks.any7_bit,Nat.testBit_and,Bool.and_eq_true,leg_bit hc,tab3_apply] at hit
  obtain ⟨x,y,⟨a,pa,xa,ay⟩,⟨b,pb,xb,byy⟩,close⟩ := hit
  suffices ∃ z, Closing k e x y z ∧ mode.Attach k s v z t by
    obtain ⟨z,ax,rest⟩ := this
    exact ⟨a,b,z,⟨x,y,xa,ay,xb,byy,ax⟩,pa,pb,rest⟩
  cases k with
  | alpha =>
    obtain rfl := shape rfl
    exact ⟨0,(hc 4 x y).1 close,True.intro⟩
  | beta => exact (lastLeg_beta_bit widths s v hc x y t).1 close

end Seven.EndGate
