module

public import Draft.Core.ThreeLimb
public import Draft.Core.DoubleMasks
public import Draft.Core.BoundaryArcs

@[expose] public section

/-!
# Extension over the two pentagons

The shared edge determines an oriented pair of hub colours. The
three-site limbs are independent once this pair has been fixed. After
translation the leftmost boundary colour is zero, leaving 16,807 tuples.
-/

namespace Seven.PentagonUnion.Overlap
open SquareMasks NamedQuery ThreeLimb

abbrev Boundary := Fin 6 → C
def radix : List ℕ := [1,7,7,7,7,7]
def digit (b : Boundary) (j : ℕ) : ℕ := if h : j < 6 then (b ⟨j,h⟩).val else 0
def index (b : Boundary) := Slice.enc radix (digit b)

private theorem ok {b : Boundary} (normal : b 0 = 0) : Slice.Ok radix (digit b) := by
  intro j hj
  change j < 6 at hj
  interval_cases j <;> simp [radix,digit,normal]

theorem full_bit {b : Boundary} (zero : b 0 = 0) : (Slice.ones radix).testBit (index b) = true :=
  Slice.ones_bit (ok zero)

theorem index_eq {b : Boundary} (normal : b 0 = 0) :
    index b = (LimbMasks.pairFin (b 1) (b 2)).val*343 + (tripleFin (b 3) (b 4) (b 5)).val := by
  simp [index,Slice.enc,Slice.size,radix,digit,normal,LimbMasks.pairFin,LimbMasks.pair,tripleFin,triple]
  ring

def col (i : Fin 6) (s : ℕ) := Slice.dig radix i.val s

theorem col_bit {b : Boundary} (zero : b 0 = 0) (i : Fin 6) (s : ℕ) :
    (col i s).testBit (index b) = s.testBit (b i).val := by
  have eq := Slice.dig_bit (d := digit b) (j := i.val) s (ok zero) i.isLt
  simpa only [col,index,digit,dite_eq_left i.isLt] using eq

def arcMask (i j : Fin 6) := any7 fun a => col i (2^a.val) &&& col j (near true a)
def eqMask (i j : Fin 6) := any7 fun a => col i (2^a.val) &&& col j (2^a.val)

theorem arc_bit {b : Boundary} (zero : b 0 = 0) (i j : Fin 6) :
    (arcMask i j).testBit (index b) = true ↔ paley (b i) (b j) := by
  simp only [arcMask,any7_bit,Nat.testBit_and,Bool.and_eq_true,col_bit zero,Nat.testBit_two_pow,
    decide_eq_true_eq,near_bit]
  constructor
  · rintro ⟨a,e,h⟩
    exact Fin.ext e ▸ h
  · intro h
    exact ⟨b i,rfl,h⟩

theorem eq_bit {b : Boundary} (zero : b 0 = 0) (i j : Fin 6) (eq : b i = b j) :
    (eqMask i j).testBit (index b) = true := by
  simp only [eqMask,any7_bit,Nat.testBit_and,Bool.and_eq_true,col_bit zero,Nat.testBit_two_pow,decide_eq_true_eq]
  exact ⟨b i,rfl,congrArg Fin.val eq⟩

def baseMasks : BoundaryMasks (Fin 6) where
  full := Slice.ones radix
  arc := arcMask
  diff i j := arcMask i j ||| arcMask j i

theorem encodes {b : Boundary} (zero : b 0 = 0) : baseMasks.Encodes (index b) b := by
  unfold baseMasks index
  exact BoundaryMasks.ofPaleyArcs radix (digit b) b arcMask (ok zero) (arc_bit zero)

def ext (lib : ThreeLimb.Library) (s t : Fin 128) := any7 fun a =>
  let both (j : Fin 3) := lib.wide s a j * lib.dense t a j
  both 0 ||| (both 1 ||| both 2)

structure Fits (s t : Fin 128) (a : Fin 8 → C) (b : Boundary) : Prop where
  center : paley (a 0) (a 1)
  left : incident (s.val.testBit 0) (a 0) (a 2) ∧ incident (s.val.testBit 1) (a 2) (a 3) ∧
    incident (s.val.testBit 2) (a 3) (a 4) ∧ incident (s.val.testBit 3) (a 4) (a 1) ∧
    incident (s.val.testBit 4) (a 2) (b 0) ∧ incident (s.val.testBit 5) (a 3) (b 1) ∧
    incident (s.val.testBit 6) (a 4) (b 2)
  right : incident (t.val.testBit 0) (a 0) (a 5) ∧ incident (t.val.testBit 1) (a 5) (a 6) ∧
    incident (t.val.testBit 2) (a 6) (a 7) ∧ incident (t.val.testBit 3) (a 7) (a 1) ∧
    incident (t.val.testBit 4) (a 5) (b 3) ∧ incident (t.val.testBit 5) (a 6) (b 4) ∧
    incident (t.val.testBit 6) (a 7) (b 5)

theorem extend {lib : ThreeLimb.Library} {s t : Fin 128} {b : Boundary} (normal : b 0 = 0)
    (hit : (ext lib s t).testBit (index b) = true) : ∃ a, Fits s t a b := by
  simp only [ext,any7_bit,Nat.testBit_or,Bool.or_eq_true] at hit
  obtain ⟨a,h⟩ := hit
  have choose : ∃ j : Fin 3, (lib.wide s a j * lib.dense t a j).testBit (index b) = true := by
    rcases h with at0 | at1 | at2
    · exact ⟨0,at0⟩
    · exact ⟨1,at1⟩
    · exact ⟨2,at2⟩
  obtain ⟨j,pair⟩ := choose
  rw [index_eq normal,lib.spaced,product_bit (lib.width ..),Bool.and_eq_true] at pair
  have here : LimbMasks.pair (b 1) (b 2) = triple (b 0) (b 1) (b 2) := by simp [triple,normal]
  obtain ⟨u,v,w,left⟩ := (lib.correct s a j (b 0) (b 1) (b 2)).1 (here ▸ pair.1)
  obtain ⟨x,y,z,right⟩ := (lib.correct t a j (b 3) (b 4) (b 5)).1 pair.2
  exact ⟨![a,hub a j,u,v,w,x,y,z],hub_arc a j,left,right⟩

theorem Fits.shift {s t : Fin 128} {a : Fin 8 → C} {b : Boundary} (h : Fits s t a b) (k : C) :
    Fits s t (fun i => a i+k) (fun i => b i+k) := by
  have move {f : Bool} {u v : C} (ok : incident f u v) := (incident_translate f u v k).2 ok
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.left
  obtain ⟨g₀,g₁,g₂,g₃,g₄,g₅,g₆⟩ := h.right
  exact ⟨(incident_translate true _ _ k).2 h.center,
    ⟨move h₀,move h₁,move h₂,move h₃,move h₄,move h₅,move h₆⟩,
    ⟨move g₀,move g₁,move g₂,move g₃,move g₄,move g₅,move g₆⟩⟩

end Seven.PentagonUnion.Overlap
