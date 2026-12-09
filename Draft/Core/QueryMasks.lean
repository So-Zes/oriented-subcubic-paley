module

public import Draft.Core.QuerySpectrum
public import Draft.Core.SquareMasks

@[expose] public section

/-!
# Bit masks for request spectra

One bit represents a boundary tuple. Each named arc and each inequality
has a mask on the same tuple space. A decision tree is evaluated using
bitwise intersection and union, including the reverse arc on every
continuation.
-/

namespace Seven.NamedQuery

variable {V : Type*} [DecidableEq V]

structure BoundaryMasks (V : Type*) where
  full : ℕ
  arc : V → V → ℕ
  diff : V → V → ℕ

namespace BoundaryMasks

structure Encodes (t : BoundaryMasks V) (n : ℕ) (b : V → Fin 7) : Prop where
  full : t.full.testBit n = true
  arc : ∀ i j, (t.arc i j).testBit n = true ↔ paley (b i) (b j)
  diff : ∀ i j, (t.diff i j).testBit n = true ↔ b i ≠ b j

def ineqMask (t : BoundaryMasks V) : List (V × V) → ℕ
  | [] => t.full
  | e::xs => t.diff e.1 e.2 &&& ineqMask t xs

omit [DecidableEq V] in
theorem ineq_bit {t : BoundaryMasks V} {n b} (h : t.Encodes n b) (l : List (V × V)) :
    (t.ineqMask l).testBit n = true ↔ ∀ e ∈ l, b e.1 ≠ b e.2 := by
  induction l with
  | nil => simp [ineqMask,h.full]
  | cons e xs ih => simp [ineqMask,Nat.testBit_and,h.diff,ih]

def request (t : BoundaryMasks V) (q : Query V) : ℕ :=
  (match q.arc with | some e => t.arc e.1 e.2 | none => t.full) &&& t.ineqMask q.different

theorem request_bit {t : BoundaryMasks V} {n b} (h : t.Encodes n b) (q : Query V) :
    (t.request q).testBit n = true ↔ q.Fits b := by
  rcases q with ⟨e,l⟩
  cases e <;> simp [request,Nat.testBit_and,ineq_bit h,h.full,h.arc,
    Query.Fits,Query.direct,Query.ineq]

def plan (t : BoundaryMasks V) : List (Query V) → ℕ
  | [] => 0
  | q::qs => t.request q ||| match q.arc with
    | none => 0
    | some e => t.arc e.2 e.1 &&& plan t qs

theorem plan_bit {t : BoundaryMasks V} {n b} (h : t.Encodes n b) (l : List (Query V)) :
    (t.plan l).testBit n = true ↔ spectrum l b := by
  induction l with
  | nil => simp [plan,spectrum]
  | cons q qs ih =>
    rcases q with ⟨e,d⟩
    cases e <;> simp [plan,request_bit h,spectrum,Nat.testBit_or,Nat.testBit_and,h.arc,ih,Query.direct]

/-- A numerical subset test gives a pointwise implication at every bit. -/
theorem bit_of_cover {x y j : ℕ} (included : x &&& y = x) (h : x.testBit j = true) :
    y.testBit j = true := by
  have eq := congrArg (fun m : ℕ => m.testBit j) included
  change (x &&& y).testBit j = x.testBit j at eq
  simpa only [Nat.testBit_and,h,Bool.true_and] using eq

end BoundaryMasks

theorem Query.Fits.translate {q : Query V} {b : V → Fin 7} (h : q.Fits b) (k : Fin 7) :
    q.Fits (fun i => b i+k) :=
  ⟨fun e he => (SquareMasks.incident_translate true _ _ k).2 (h.1 e he),
    fun e he eq => h.2 e he (add_right_cancel eq)⟩

theorem translate_spectrum {qs : List (Query V)} {b : V → Fin 7} (h : spectrum qs b) (k : Fin 7) :
    spectrum qs (fun i => b i+k) := by
  induction qs with
  | nil => exact h.elim
  | cons q qs ih =>
    rcases h with atHead | ⟨e,he,rev,more⟩
    · exact Or.inl (atHead.translate k)
    · exact Or.inr ⟨e,he,(SquareMasks.incident_translate true _ _ k).2 rev,ih more⟩

end Seven.NamedQuery
