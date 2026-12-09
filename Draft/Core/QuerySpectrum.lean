module

public import Draft.Core.RequestTree

@[expose] public section

/-!
# Separating request legality from boundary colours

Each successful move contributes its set of colourings. A refused move
restricts the rest of the spectrum by the reverse arc just learned.
Thus orientations choosing the same strategy share both its legality
proof and its boundary spectrum.
-/

namespace Seven.NamedQuery

variable {V : Type*} [DecidableEq V]

def Playable (blocked : V → V → Prop) (n : ℕ) : Finset (V × V) → List (Query V) → Prop
  | K, [] => Inconsistent blocked K
  | K, q::qs => q.Legal n ∧ ∀ e ∈ q.direct, Playable blocked n (insert e.swap K) qs

def spectrum : List (Query V) → (V → Fin 7) → Prop
  | [], _ => False
  | q::qs, b => q.Fits b ∨ (∃ e ∈ q.direct, paley (b e.2) (b e.1) ∧ spectrum qs b)

theorem Playable.wins {blocked : V → V → Prop} {n : ℕ} {endOK : (V → Fin 7) → Prop}
    {K : Finset (V × V)} {qs : List (Query V)} (works : Playable blocked n K qs)
    (covered : ∀ b, Respects K b → spectrum qs b → endOK b) : Wins blocked n endOK K qs := by
  induction qs generalizing K with
  | nil => exact works
  | cons q qs ih =>
    refine ⟨works.1,fun b seen good => covered b seen (Or.inl good),?_⟩
    intro e he
    apply ih (works.2 e he)
    intro b seen good
    exact covered b (fun a ha => seen a (Finset.mem_insert_of_mem ha)) (Or.inr
      ⟨e,he,seen e.swap (Finset.mem_insert_self ..),good⟩)

variable {m : ℕ}

private instance (A : Finset (Fin m × Fin m)) : Decidable (Matched A) := by
  unfold Matched PairTable.Apart
  infer_instance

private instance (q : Query (Fin m)) (n : ℕ) : Decidable (q.Legal n) := by
  unfold Query.Legal
  infer_instance

def legalCheck (ban : Fin m → Fin m → Bool) (n : ℕ) : Finset (Fin m × Fin m) → List (Query (Fin m)) → Bool
  | K, [] => decide (∃ e ∈ K, ban e.1 e.2 = true ∨ e.swap ∈ K)
  | K, q::qs => decide (q.Legal n) && match q.arc with
    | none => true
    | some e => legalCheck ban n (insert e.swap K) qs

theorem legalCheck_sound (ban : Fin m → Fin m → Bool) (n : ℕ) (K : Finset (Fin m × Fin m))
    (qs : List (Query (Fin m))) (cert : legalCheck ban n K qs = true) :
    Playable (fun i j => ban i j = true) n K qs := by
  induction qs generalizing K with
  | nil =>
    change ∃ e ∈ K, ban e.1 e.2 = true ∨ e.swap ∈ K
    exact of_decide_eq_true cert
  | cons q qs ih =>
    rw [legalCheck,Bool.and_eq_true] at cert
    refine ⟨of_decide_eq_true cert.1,?_⟩
    intro e he
    rcases q with ⟨arc,neq⟩
    cases arc with
    | none => simp [Query.direct] at he
    | some d =>
      have ed : e = d := by simpa [Query.direct] using he
      subst e
      exact ih _ cert.2

end Seven.NamedQuery
