module

public import Draft.Core.OpenFront

@[expose] public section

/-! # Joining the two directed path searches at a common branch colour -/

namespace Seven.PathWord.OpenWord

open Finset

theorem front_append (L : ℕ → Colours) (xs ys : List (ℕ × Bool)) (U : Colours) :
    front L (xs++ys) U=front L ys (front L xs U) := by
  induction xs generalizing U with
  | nil => rfl
  | cons p xs ih => cases p; exact ih _

theorem front_mono {L M : ℕ → Colours} {xs : List (ℕ × Bool)} (relabels : ∀ p ∈ xs, L p.1 ⊆ M p.1)
    {U B : Colours} (start : U ⊆ B) : front L xs U ⊆ front M xs B := by
  induction xs generalizing U B with
  | nil => exact start
  | cons p xs ih =>
    obtain ⟨v,s⟩ := p
    apply ih (fun p hp => relabels p (List.mem_cons_of_mem _ hp))
    intro x hx
    obtain ⟨y,both,edge⟩ := mem_spread.1 hx
    exact mem_spread.2 ⟨y,mem_inter.2 ⟨start (mem_inter.1 both).1,
      relabels (v,s) List.mem_cons_self (mem_inter.1 both).2⟩,edge⟩

def backward (last : ℕ) : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | (_,s)::xs => backward last xs ++ [(nextName last xs,!s)]

def backFront (last : ℕ) (L : ℕ → Colours) : List (ℕ × Bool) → Colours → Colours
  | [],B => B
  | (_,s)::xs,B => spread (!s) (backFront last L xs B ∩ L (nextName last xs))

theorem read_backward (last : ℕ) (L : ℕ → Colours) (xs : List (ℕ × Bool)) (B : Colours) :
    front L (backward last xs) B=backFront last L xs B := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨v,s⟩ := p
    rw [backward,front_append,ih]
    rfl

theorem dual (last : ℕ) (L : ℕ → Colours) (xs : List (ℕ × Bool)) (U Z : Colours) :
    (∃ x ∈ front L xs U, x ∈ L last ∧ x ∈ Z) ↔
      ∃ x ∈ U, x ∈ L (nextName last xs) ∧ x ∈ backFront last L xs Z := by
  induction xs generalizing U with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨v,s⟩ := p
    rw [front,ih]
    constructor
    · rintro ⟨b,step,atB,other⟩
      obtain ⟨a,both,edge⟩ := mem_spread.1 step
      exact ⟨a,(mem_inter.1 both).1,(mem_inter.1 both).2,
        mem_spread.2 ⟨b,mem_inter.2 ⟨other,atB⟩,incident_not.2 edge⟩⟩
    · rintro ⟨a,atU,atA,reach⟩
      obtain ⟨b,both,edge⟩ := mem_spread.1 reach
      exact ⟨b,mem_spread.2 ⟨a,mem_inter.2 ⟨atU,atA⟩,incident_not.1 edge⟩,(mem_inter.1 both).2,(mem_inter.1 both).1⟩

theorem join_halves (last : ℕ) (L : ℕ → Colours) (left right : List (ℕ × Bool)) {x : Colour}
    (fromLeft : x ∈ front L left univ) (middle : x ∈ L (nextName last right))
    (fromRight : x ∈ front L (backward last right) univ) :
    (front L (left++right) univ ∩ L last).Nonempty := by
  rw [front_append]
  obtain ⟨c,reach,atLast,_⟩ := (dual last L right (front L left univ) univ).2
    ⟨x,fromLeft,middle,(read_backward last L right univ) ▸ fromRight⟩
  exact ⟨c,mem_inter.2 ⟨reach,atLast⟩⟩

end Seven.PathWord.OpenWord
