module

public import Draft.Parts.Kernel.Slice
public import Draft.Parts.Arcs.Labels

@[expose] public section

/-!
# Boundary relations for a square

There are 343 quadruples after the first boundary label is translated to
zero. Bit number 49b₁ + 7b₂ + b₃ represents the boundary labels 0,b₁,b₂,b₃.
Fixing colours at two opposite corners makes the other two choices
independent, so the square relation takes two seven-term unions per pair.
-/

namespace Seven.SquareMasks

abbrev Labels := Fin 4 → Fin 7

def radix : List ℕ := [1,7,7,7]

def digit (b : Labels) (j : ℕ) : ℕ := if h : j < 4 then (b ⟨j,h⟩).val else 0

def index (b : Labels) : ℕ := Slice.enc radix (digit b)

theorem digit_ok {b : Labels} (normal : b 0 = 0) : Slice.Ok radix (digit b) := by
  intro j hj
  change j < 4 at hj
  interval_cases j <;> simp [radix, digit, normal]

/-- A mask on one boundary coordinate, expanded to all four coordinates. -/
def col (i : Fin 4) (mask : ℕ) : ℕ := Slice.dig radix i.val mask

theorem col_bit {b : Labels} (normal : b 0 = 0) (i : Fin 4) (mask : ℕ) :
    (col i mask).testBit (index b) = mask.testBit (b i).val := by
  have h := Slice.dig_bit (d := digit b) (j := i.val) mask (digit_ok normal) i.isLt
  simpa only [col, index, digit, dite_eq_left i.isLt] using h

/-- Seven-bit in- and out-neighbour sets. -/
def near (s : Bool) (x : Fin 7) : ℕ :=
  if s then ![22,44,88,49,98,69,11] x else ![104,81,35,70,13,26,52] x

theorem near_bit : ∀ (s : Bool) (x y : Fin 7),
    (near s x).testBit y.val = true ↔ incident s x y := by decide +kernel

/-- Existential choice of one colour, evaluated for every boundary at once. -/
def any7 (f : Fin 7 → ℕ) : ℕ :=
  f 0 ||| (f 1 ||| (f 2 ||| (f 3 ||| (f 4 ||| (f 5 ||| f 6)))))

theorem any7_bit (f : Fin 7 → ℕ) (n : ℕ) :
    (any7 f).testBit n = true ↔ ∃ x, (f x).testBit n = true := by
  simp only [any7, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro (h | h | h | h | h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
    · exact ⟨6,h⟩
  · rintro ⟨x,h⟩
    fin_cases x <;> tauto

def guarded (flag : Bool) (mask : ℕ) : ℕ := if flag then mask else 0

theorem guarded_bit (flag : Bool) (mask n : ℕ) :
    (guarded flag mask).testBit n = true ↔ flag = true ∧ mask.testBit n = true := by
  cases flag <;> simp [guarded]

def fixed (o i : ℕ) (x y : Fin 7) : Bool := (near (o.testBit i) x).testBit y.val

def spoke (o : ℕ) (i : Fin 4) (x : Fin 7) : ℕ := col i (near (o.testBit (4+i.val)) x)

def squareMask (o : ℕ) : ℕ :=
  any7 fun b => any7 fun d =>
    spoke o 1 b &&& (spoke o 3 d &&&
      ((any7 fun a => guarded (fixed o 0 a b && fixed o 3 d a) (spoke o 0 a)) &&&
        (any7 fun c => guarded (fixed o 1 b c && fixed o 2 c d) (spoke o 2 c))))

def Fits (o : ℕ) (a b : Labels) : Prop :=
  (∀ i : Fin 4, incident (o.testBit i.val) (a i) (a (i+1))) ∧
    ∀ i : Fin 4, incident (o.testBit (4+i.val)) (a i) (b i)

theorem square_bit {b : Labels} (normal : b 0 = 0) {o : ℕ}
    (hit : (squareMask o).testBit (index b) = true) : ∃ a, Fits o a b := by
  simp only [squareMask, any7_bit, Nat.testBit_and, Bool.and_eq_true, guarded_bit,
    spoke, col_bit normal, fixed, near_bit] at hit
  obtain ⟨v, t, hv, ht, ⟨u, ⟨uv, tu⟩, hu⟩, w, ⟨vw, wt⟩, hw⟩ := hit
  refine ⟨![u,v,w,t], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact uv
    · exact vw
    · exact wt
    · exact tu
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
    · exact ht

theorem incident_translate : ∀ (s : Bool) (x y k : Fin 7),
    incident s (x+k) (y+k) ↔ incident s x y := by decide +kernel

theorem Fits.translate {o : ℕ} {a b : Labels} (fit : Fits o a b) (k : Fin 7) :
    Fits o (fun i => a i + k) (fun i => b i + k) :=
  ⟨fun i => (incident_translate ..).2 (fit.1 i), fun i => (incident_translate ..).2 (fit.2 i)⟩

end Seven.SquareMasks
