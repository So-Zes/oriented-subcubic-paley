module

public import Draft.Core.ShapeNames
public import Draft.Core.Pentagon

@[expose] public section

/-!
# The two length-three replacements in a good-oriented run

Replacing the two prescribed arcs with length-three paths gives a graph
on at most twelve names. Each rejected pair has either an untouched short
cycle or two distinct pentagons with a common edge. The remaining pairs
are the opposite arcs of the square of the two-ended six-vertex chain.
-/

namespace Seven
namespace RunTable

open PairTable

/-- The four new names are internal to the two replacement paths. -/
abbrev Slot := Fin 8 ⊕ Fin 4
abbrev LiftEdge := Slot × Slot

def expand (old : List Edge) (e f : Edge) : List LiftEdge :=
  old.map (Prod.map Sum.inl Sum.inl) ++
    [(.inl e.1, .inr 0), (.inr 0, .inr 1), (.inr 1, .inl e.2),
     (.inl f.1, .inr 2), (.inr 2, .inr 3), (.inr 3, .inl f.2)]

def num : Slot → ℕ
  | .inl i => i.val
  | .inr j => 8 + j.val

theorem num_bound (i : Slot) : num i < 12 := by
  cases i with
  | inl i => change i.val < 12; omega
  | inr i => change 8 + i.val < 12; omega

theorem num_injective : Function.Injective num := by
  intro i j eq
  cases i with
  | inl i => cases j with
    | inl j => exact congrArg Sum.inl (Fin.ext eq)
    | inr j => change i.val = 8 + j.val at eq; omega
  | inr i => cases j with
    | inl j => change 8 + i.val = j.val at eq; omega
    | inr j => exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel eq))

def slotIndex (e : LiftEdge) := 12 * num e.1 + num e.2

theorem slotIndex_injective : Function.Injective slotIndex := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  change 12 * num a + num b = 12 * num c + num d at eq
  have := num_bound b
  have := num_bound d
  exact Prod.ext (num_injective (show num a = num c by omega))
    (num_injective (show num b = num d by omega))

def liftMask : List LiftEdge → ℕ
  | [] => 0
  | e :: es => (2 ^ slotIndex e) ||| liftMask es

theorem liftBit (l : List LiftEdge) (e : LiftEdge) : (liftMask l).testBit (slotIndex e) = true ↔ e ∈ l := by
  induction l with
  | nil => simp [liftMask]
  | cons a es ih =>
    simp only [liftMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, slotIndex_injective.eq_iff, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def adjacent (m : ℕ) (x y : Slot) := m.testBit (slotIndex (x,y)) || m.testBit (slotIndex (y,x))

theorem adjacent_sound {l : List LiftEdge} {x y : Slot} (h : adjacent (liftMask l) x y = true) :
    Nb l.toFinset x y := by simpa [adjacent, Nb, liftBit] using h

def number (i : Fin 12) : Slot := if h : i.val < 8 then .inl ⟨i,h⟩ else .inr ⟨i.val - 8, by omega⟩

structure Fork where
  x : Slot
  y : Slot
  a : Slot
  b : Slot
  c : Slot
  d : Slot
  e : Slot
  f : Slot

def fork (x y a b c d e f : Fin 12) : Fork :=
  ⟨number x, number y, number a, number b, number c, number d, number e, number f⟩

def path (m : ℕ) (x a b c y : Slot) : Bool :=
  decide [x,a,b,c,y].Nodup && (adjacent m x a && (adjacent m a b && (adjacent m b c && adjacent m c y)))

theorem path_sound {l : List LiftEdge} {x a b c y : Slot} (h : path (liftMask l) x a b c y = true) :
    PentPath l.toFinset x a b c y := by
  simp only [path, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, adjacent_sound h.2.1, adjacent_sound h.2.2.1, adjacent_sound h.2.2.2.1, adjacent_sound h.2.2.2.2⟩

def Fork.fits (w : Fork) (m : ℕ) : Bool :=
  adjacent m w.x w.y && (path m w.x w.a w.b w.c w.y && (path m w.x w.d w.e w.f w.y &&
    decide (¬ (w.a = w.d ∧ w.b = w.e ∧ w.c = w.f))))

theorem Fork.conflict {l : List LiftEdge} (w : Fork) (h : w.fits (liftMask l) = true) :
    ¬ NoSharedPentagon l.toFinset := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fun separated => h.2.2.2 (separated _ _ _ _ _ _ _ _ (adjacent_sound h.1)
    (path_sound h.2.1) (path_sound h.2.2.1))

def forks : List Fork :=
  [fork 0 2 4 1 3 8 9 3, fork 0 2 4 1 3 10 11 3, fork 0 3 4 1 2 9 8 2,
   fork 0 3 4 1 2 11 10 2, fork 0 1 2 5 3 2 8 9, fork 0 1 2 5 3 2 9 8,
   fork 0 1 2 5 3 2 10 11, fork 0 1 2 5 3 2 11 10, fork 0 1 3 5 2 3 8 9,
   fork 0 1 3 5 2 3 9 8, fork 0 1 3 5 2 3 10 11, fork 0 1 3 5 2 3 11 10,
   fork 0 2 3 4 1 3 6 5, fork 0 2 4 1 3 9 8 3, fork 0 2 4 1 3 11 10 3,
   fork 0 3 4 1 2 8 9 2, fork 0 3 4 1 2 10 11 2]

def Through {V : Type*} (B : Finset (V × V)) (x z y : V) : Prop :=
  ((x,z) ∈ B ∧ (z,y) ∈ B) ∨ ((y,z) ∈ B ∧ (z,x) ∈ B)

/-- Opposite requested arcs in a β₁β square, with both directed closing paths. -/
def BetaSquare {V : Type*} (B : Finset (V × V)) (e f : V × V) : Prop :=
  ∃ z w, [e.1,e.2,f.1,f.2,z,w].Nodup ∧ (e.1,f.2) ∈ B ∧ (f.1,e.2) ∈ B ∧
    Through B e.1 z f.1 ∧ Through B e.2 w f.2

def throughB (m : ℕ) (x z y : Fin 8) :=
  let bit (a b : Fin 8) := m.testBit (index (a,b))
  (bit x z && bit z y) || (bit y z && bit z x)

def betaB (m : ℕ) (e f : Edge) (z w : Fin 8) : Bool :=
  decide [e.1,e.2,f.1,f.2,z,w].Nodup && (m.testBit (index (e.1,f.2)) &&
    (m.testBit (index (f.1,e.2)) && (throughB m e.1 z f.1 && throughB m e.2 w f.2)))

theorem beta_sound {l : List Edge} {e f : Edge} {z w : Fin 8} (ok : betaB (packed l) e f z w = true) :
    BetaSquare l.toFinset e f := by
  refine ⟨z, w, ?_⟩
  simpa [betaB, throughB, Through, bit_iff] using ok

def runCheck (l : List Edge) : Bool :=
  l.all fun e => l.all fun f => e == f ||
    (let old := trim l e f
     let m := packed old
     witnesses.any (fun p => p.fits m) ||
       (let lifted := liftMask (expand old e f)
        forks.any (fun p => p.fits lifted) || (betaB m e f 4 5 || betaB m e f 5 4)))

theorem runCheck_sound {l : List Edge} (ok : runCheck l = true) {e f : Edge}
    (he : e ∈ l) (hf : f ∈ l) (ne : e ≠ f) :
    ¬ Girth5 (trim l e f).toFinset ∨ ¬ NoSharedPentagon (expand (trim l e f) e f).toFinset ∨
      BetaSquare (trim l e f).toFinset e f := by
  simp only [runCheck, List.all_eq_true] at ok
  have h := ok e he f hf
  simp only [Bool.or_eq_true, beq_iff_eq, ne, false_or, List.any_eq_true] at h
  rcases h with ⟨p, _, hp⟩ | ⟨p, _, hp⟩ | b | b
  · exact Or.inl (p.not_girth hp)
  · exact Or.inr (Or.inl (p.conflict hp))
  · exact Or.inr (Or.inr (beta_sound b))
  · exact Or.inr (Or.inr (beta_sound b))

set_option maxRecDepth 10000 in
theorem gamma_checked : ∀ r l, runCheck (diamond r l) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem square_checked : ∀ s r l t k, runCheck (four s r l t k) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem sporadic_checked : (sporadic.all fun l => runCheck l && runCheck (l.map Prod.swap)) = true := by
  decide +kernel

theorem shape_checked {l : List Edge} (h : Shape l) : runCheck l = true := by
  cases h with
  | gamma r l => exact gamma_checked r l
  | square s r l t k => exact square_checked s r l t k
  | spor l hl => exact (Bool.and_eq_true_iff.1 (List.all_eq_true.1 sporadic_checked l hl)).1
  | reversed l hl => exact (Bool.and_eq_true_iff.1 (List.all_eq_true.1 sporadic_checked l hl)).2

end RunTable
end Seven
