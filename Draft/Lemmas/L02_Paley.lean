module

public import Draft.Lemmas.L01_Tournament

@[expose] public section

namespace Seven

/-- The quadratic-residue tournament on seven elements. -/
def paley (a b : Fin 7) : Prop :=
  (b - a).val = 1 ∨ (b - a).val = 2 ∨ (b - a).val = 4

/-- A directed incidence between an old colour and a new colour. -/
def incident (s : Bool) (a b : Fin 7) : Prop :=
  if s then paley a b else paley b a

theorem paley_extension : LabelTournament paley ∧
    ∀ a b : Fin 7, a ≠ b → ∀ s t : Bool, ∃ c : Fin 7, incident s a c ∧ incident t b c := by
  unfold LabelTournament IsAsymmetric incident paley
  decide +kernel

end Seven
