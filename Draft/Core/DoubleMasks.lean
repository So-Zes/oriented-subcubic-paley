module

public import Draft.Core.DoubleQuery

@[expose] public section

/-!
# Checkable strategies with crossed and nested refusals

A successful request contributes the intersection of its arc masks.
A continued branch also imposes every arc disclosed by that refusal.
-/

namespace Seven.NamedQuery
open PairTable SquareMasks

namespace Plan

variable {m : ℕ}
abbrev Pairs (m : ℕ) := Finset (Fin m × Fin m)

private instance (A : Pairs m) : Decidable (Matched A) := by
  unfold Matched Apart
  infer_instance

private instance (q : Query (Fin m)) (n : ℕ) : Decidable (q.Legal n) := by
  unfold Query.Legal
  infer_instance

private instance (e f : Fin m × Fin m) : Decidable (Apart e f) := by unfold Apart; infer_instance

def check (ban : Fin m → Fin m → Bool) (impossible : ℕ → Pairs m → Bool) (bound : ℕ) :
    Plan (Fin m) → Pairs m → Bool
  | .dead tag, K => impossible tag K
  | .one q, _ => decide (q.Legal bound ∧ ∀ e ∈ q.direct, ban e.2 e.1 = true)
  | .two e f qs, K => decide (Matched {e,f} ∧ Apart e f ∧ ban e.2 e.1 = true ∧ ban f.2 f.1 = true) &&
      (List.finRange 3).all fun j => check ban impossible bound (qs j) (K ∪ disclosures e f j)

theorem check_sound {ban : Fin m → Fin m → Bool} {impossible : ℕ → Pairs m → Bool} {bound : ℕ}
    {plan : Plan (Fin m)} {K : Pairs m} (ok : plan.check ban impossible bound K = true) :
    plan.Legal (fun i j => ban i j = true) (fun t l => impossible t l = true) bound K := by
  induction plan generalizing K with
  | dead t => exact ok
  | one q =>
    change q.Legal bound ∧ ∀ e ∈ q.direct, ban e.2 e.1 = true
    exact of_decide_eq_true ok
  | two e f qs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies] at ok
    exact ⟨ok.1.1,ok.1.2.1,ok.1.2.2.1,ok.1.2.2.2,fun j => ih j (ok.2 j)⟩

local instance : Std.Commutative Nat.land := ⟨Nat.and_comm⟩
local instance : Std.Associative Nat.land := ⟨Nat.and_assoc⟩

def conjunction (t : BoundaryMasks (Fin m)) (K : Pairs m) :=
  K.fold Nat.land t.full (fun e => t.arc e.1 e.2)

private theorem conjunction_bit (t : BoundaryMasks (Fin m)) {n b} (h : t.Encodes n b) (K : Pairs m) :
    (conjunction t K).testBit n = true ↔ Respects K b := by
  induction K using Finset.induction_on with
  | empty => simp [conjunction,h.full,Respects]
  | @insert e K ne ih =>
    have step : conjunction t (insert e K) = t.arc e.1 e.2 &&& conjunction t K := Finset.fold_insert ne
    rw [step,Nat.testBit_and,Bool.and_eq_true,h.arc,ih]
    simp only [Respects,Finset.forall_mem_insert]

def bits (t : BoundaryMasks (Fin m)) : Plan (Fin m) → ℕ
  | .dead _ => 0
  | .one q => t.request q
  | .two e f qs => (t.arc e.1 e.2 &&& t.arc f.1 f.2) |||
      ((conjunction t (disclosures e f 0) &&& bits t (qs 0)) |||
       (conjunction t (disclosures e f 1) &&& bits t (qs 1)) |||
       (conjunction t (disclosures e f 2) &&& bits t (qs 2)))

theorem bits_spec (t : BoundaryMasks (Fin m)) {n b} (h : t.Encodes n b) (plan : Plan (Fin m)) :
    (bits t plan).testBit n = true ↔ plan.Spectrum b := by
  induction plan with
  | dead => simp [bits,Spectrum]
  | one q => exact t.request_bit h q
  | two e f qs ih =>
    simp only [bits,Spectrum,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      h.arc,conjunction_bit t h,ih]
    constructor
    · rintro (done | ((b₀ | b₁) | b₂))
      · exact Or.inl done
      · exact Or.inr ⟨0,b₀⟩
      · exact Or.inr ⟨1,b₁⟩
      · exact Or.inr ⟨2,b₂⟩
    · rintro (done | ⟨j,hj⟩)
      · exact Or.inl done
      · fin_cases j
        · exact Or.inr (Or.inl (Or.inl hj))
        · exact Or.inr (Or.inl (Or.inr hj))
        · exact Or.inr (Or.inr hj)

theorem shift {plan : Plan (Fin m)} {b : Fin m → Fin 7} (h : plan.Spectrum b) (k : Fin 7) :
    plan.Spectrum (fun i => b i+k) := by
  have move {x y : Fin 7} (edge : paley x y) := (incident_translate true x y k).2 edge
  induction plan with
  | dead => exact h.elim
  | one q => exact h.translate k
  | two e f qs ih =>
    rcases h with ⟨a,b⟩ | ⟨j,seen,tail⟩
    · exact Or.inl ⟨move a,move b⟩
    · exact Or.inr ⟨j,fun e he => move (seen e he),ih j tail⟩

end Plan
end Seven.NamedQuery
