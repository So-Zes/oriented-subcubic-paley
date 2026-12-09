module

public import Draft.Core.OpenFront

@[expose] public section

/-! # Terminal fronts of paths with ordinary marks and isolated fixed arms

The same counts apply to any incoming front. They therefore cover both
a complete word with closed ends and its suffix after an open run has
been assigned.
-/

namespace Seven.PathWord.OpenWord

open Finset

/-- The first index records whether the previous site was fixed, so the
next site can only be fixed if its predecessor was marked. The second
index records the final site and the resulting terminal bound. -/
inductive ClosedLetters (L : ℕ → Colours) : Bool → Bool → List (ℕ × Bool) → Prop
  | nil (prev : Bool) : ClosedLetters L prev prev []
  | mark {prev final v s xs} (large : 5 ≤ (L v).card) (tail : ClosedLetters L false final xs) :
    ClosedLetters L prev final ((v,s)::xs)
  | fixed {final v s xs} (large : 3 ≤ (L v).card) (tail : ClosedLetters L true final xs) :
    ClosedLetters L false final ((v,s)::xs)

theorem ClosedLetters.propagate {L : ℕ → Colours} {p q : Bool} {xs : List (ℕ × Bool)}
    (letters : ClosedLetters L p q xs) (U : Colours) (large : (if p then 5 else 6) ≤ U.card) :
    (if q then 5 else 6) ≤ (front L xs U).card := by
  induction letters generalizing U with
  | nil => exact large
  | @mark prev _ v s _ enough _ ih =>
    apply ih
    apply spread_six
    have meet := inter_count U (L v)
    cases prev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at large <;> omega
  | @fixed _ v s _ enough _ ih =>
    apply ih
    apply spread_five
    have meet := inter_count U (L v)
    change 6≤U.card at large
    omega

/-- The end leaf needs only three allowed labels, even if the last
interior site was a fixed contact. -/
theorem ClosedLetters.end_front {L : ℕ → Colours} {p q : Bool} {xs : List (ℕ × Bool)}
    (letters : ClosedLetters L p q xs) (U E : Colours) (large : (if p then 5 else 6) ≤ U.card)
    (end' : 3≤E.card) : (front L xs U ∩ E).Nonempty := by
  have bound := letters.propagate U large
  have overlap := inter_count (front L xs U) E
  apply card_pos.1
  cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at bound <;> omega

/-- A closed physical word with arbitrary path signs and arbitrary repeated
exterior labels. Its two boundary palettes may be any two supersets of
three labels. -/
theorem closed_certificate {W : OpenWord} {v : ℕ} {s : Bool} {xs : List (ℕ × Bool)}
    (path : W.path=(v,s)::xs) (links : W.links ⊆ W.required)
    (read : ∀ f : ℕ → Colour, QMap W.required f → 3≤(W.palette f v).card ∧
      3≤(W.palette f W.last).card ∧ ∃ final, ClosedLetters (W.palette f) false final xs) :
    W.FrontCertificate := by
  intro f required
  obtain ⟨start,stop,final,letters⟩ := read f required
  refine ⟨f,fun _ _ => rfl,required.mono links,?_⟩
  rw [path,front,univ_inter]
  exact letters.end_front _ _ (spread_six s start) stop

end Seven.PathWord.OpenWord
