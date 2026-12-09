module

public import Draft.Core.EndGateProtocol
public import Draft.Parts.Kernel.RowCache

@[expose] public section

/-!
# Evaluating the tight ends with balanced digit columns

The twelve views use the same edge, tip and seam masks as the physical
end. The column builder is a parameter, so the referee's equality for
balanced columns gives the original certificate on the entire relation.
-/

namespace Seven.EndGate.Fast
open Compute

abbrev Digit := List Nat → Nat → Nat → Nat

private def closing (digit : Digit) (mode : Mode) (long : Bool) (w : Width)
    (col : EdgeLib) (x y t : C) : Nat :=
  if long then
    let ax (z : C) := col 4 x z &&& col 5 z y
    let tip (z : C) := digit (rad w 14) 6 (near false z ||| (near true z <<< 7))
    let seam (u v : C) := digit (rad w 14) 6 (primitive 1 u v)
    match mode with
    | .plain => any7 fun z => ax z &&& tip z
    | .triple => ax t
    | .sew true forward => any7 fun z => ax z &&& (if forward then seam z t else seam t z)
    | .sew false forward => any7 fun z => guarded ((near forward z).testBit t.val) (ax z)
  else col 4 x y

private def table (digit : Digit) (mode : Mode) (long back : Bool)
    (passing : Option Bool) (w : Width) : C → C → C → Nat :=
  let col := tab3 fun i x y => digit (rad w (last mode long)) i.val (primitive (w i) x y)
  let left := leg col 0 1 back passing
  let right := leg col 2 3 back (reversePass passing)
  let final := tab3 (closing digit mode long w col)
  fun z a b => any7 fun x => any7 fun y => left x y a &&& (right x y b &&& final x y z)

def view (digit : Digit) (d : Diagram) (v : Fin 12) : Bool :=
  let w := unpack d.code
  let pass := passOf v
  if v.val < 3 then
    let c := table digit .plain d.long d.back pass w
    Diagonal.checkPlane pass.isSome (Slice.ones (rad w (last .plain d.long)))
      (fun a b => c 0 (b+a) b)
  else if d.long then
    let mode := modeOf v
    let c := table digit mode true d.back pass w
    Profile.checkPlane pass.isSome (Slice.ones (rad w (last mode true)))
      (fun z i => c z (coord (i.val/7)) (coord i.val))
  else true

theorem literal (d : Diagram) (v : Fin 12) : view Slice.dig d v = verifyView d v := rfl

theorem certificate {d : Diagram} {v : Fin 12} (ok : view Slice.fdig d v = true) : Certificate d v := by
  have agree : Slice.fdig = Slice.dig := by
    funext radix i digits
    exact Slice.fdig_eq radix i digits
  rw [agree, literal] at ok
  exact ok

end Seven.EndGate.Fast
