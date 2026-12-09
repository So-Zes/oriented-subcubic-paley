module

public import Draft.Core.PathStateData

@[expose] public section

/-!
# Semantics of the rows of the alternating-path table

A row fixes the colour of the starting vertex. A step extends the
existential colour relation by one oriented path edge and intersects
with the allowed colours of the new exterior port.
-/

namespace Seven.AlternatingPath

open CleanWindow

private theorem post_checked : ∀ (m : Mask) (a : Colour), bit (post m) a = true ↔
    ∃ z, bit m z = true ∧ Slice.Arc z.val a.val := by decide +kernel

theorem bit_post {m : Mask} {a : Colour} : bit (post m) a = true ↔
    ∃ z, bit m z = true ∧ paley z a := by simpa only [palette_arc_iff] using post_checked m a

theorem bit_port {out : Bool} {t z : Colour} : bit (portMask out t) z = true ↔ incident out z t := by
  cases out <;> simp [portMask]

def advance (out : Bool) (t : Colour) (m : Mask) : Mask :=
  meet (if out then post m else pre m) (portMask (!out) t)

theorem bit_advance {out : Bool} {t y : Colour} {m : Mask} : bit (advance out t m) y = true ↔
    ∃ z, bit m z = true ∧ incident out z y ∧ incident (!out) y t := by
  cases out <;> simp [advance, bit_post, bit_port] <;> tauto

def initial (k : Kind) (x : Colour) : Mask :=
  if bit (portMask k.portOut 0) x then single x else 0

theorem bit_initial {k : Kind} {x y : Colour} : bit (initial k x) y = true ↔
    x = y ∧ incident k.portOut x 0 := by
  by_cases allowed : bit (portMask k.portOut 0) x = true
  · rw [initial,ite_eq_left allowed,bit_single]
    exact ⟨fun e => ⟨e.symm,bit_port.1 allowed⟩,fun h => h.1.symm⟩
  · rw [initial,ite_eq_right allowed]
    have no : ¬ incident k.portOut x 0 := fun h => allowed (bit_port.2 h)
    simp only [no,and_false,iff_false]
    simp [bit]

def baseRows (k : Kind) (a b x : Colour) :=
  advance (!k.pathOut) b (advance k.pathOut a (initial k x))

def terminal (w : ℕ) : Colour := ⟨(w >>> 49) % 7, Nat.mod_lt _ (by decide)⟩

/-- The encoded representative has matching final port and fits row by row. -/
def agrees (w : ℕ) (t : Colour) (r : Colour → Mask) : Bool :=
  (terminal w == t) && (List.finRange 7).all fun x => includes (r x) (chunk w x.val)

theorem agrees_sound {w : ℕ} {t : Colour} {r : Colour → Mask} (ok : agrees w t r = true) :
    terminal w = t ∧ ∀ x y : Colour, bit (chunk w x.val) y = true → bit (r x) y = true := by
  obtain ⟨same, rows⟩ := Bool.and_eq_true_iff.1 ok
  exact ⟨beq_iff_eq.1 same, fun x y => includes_sound (List.all_eq_true.1 rows x (List.mem_finRange x)) (x := y)⟩

def checkBase (k : Kind) (a b : Colour) : Bool :=
  agrees (code k k.pathOut (seed k a b)) b (baseRows k a b)

def checkNext (k : Kind) (out : Bool) (i : Record k) (t : Colour) : Bool :=
  agrees (code k (!out) (next k out i t)) t (fun x => advance out t (chunk (code k out i) x.val))

/-- A colour relation contains all entries of one representative. -/
def Represents (w : ℕ) (R : Colour → Colour → Prop) : Prop :=
  ∀ x y : Colour, bit (chunk w x.val) y = true → R x y

def Start (k : Kind) (x y : Colour) : Prop := x = y ∧ incident k.portOut x 0

def Snoc (out : Bool) (t : Colour) (R : Colour → Colour → Prop) (x y : Colour) : Prop :=
  ∃ z, R x z ∧ incident out z y ∧ incident (!out) y t

theorem base_sound {k : Kind} {a b : Colour} (check : checkBase k a b = true) :
    terminal (code k k.pathOut (seed k a b)) = b ∧
      Represents (code k k.pathOut (seed k a b)) (Snoc (!k.pathOut) b (Snoc k.pathOut a (Start k))) := by
  obtain ⟨same,rows⟩ := agrees_sound check
  refine ⟨same,fun x y ok => ?_⟩
  obtain ⟨z,mid,zy,yt⟩ := bit_advance.1 (rows x y ok)
  obtain ⟨p,init,pz,za⟩ := bit_advance.1 mid
  exact ⟨z,⟨p,bit_initial.1 init,pz,za⟩,zy,yt⟩

theorem next_sound {k : Kind} {out : Bool} {i : Record k} {t : Colour} {R : Colour → Colour → Prop}
    (check : checkNext k out i t = true) (old : Represents (code k out i) R) :
    terminal (code k (!out) (next k out i t)) = t ∧
      Represents (code k (!out) (next k out i t)) (Snoc out t R) := by
  obtain ⟨same,rows⟩ := agrees_sound check
  refine ⟨same,fun x y ok => ?_⟩
  obtain ⟨p,picked,py,yt⟩ := bit_advance.1 (rows x y ok)
  exact ⟨p,old x p picked,py,yt⟩

end Seven.AlternatingPath
