module

public import Draft.Lemmas.L02_Paley

@[expose] public section

namespace Seven

local instance threePathDecidable : DecidableRel paley := fun a b => by
  unfold paley
  infer_instance

local instance threePathIncident (s : Bool) (a b : Fin 7) : Decidable (incident s a b) := by
  cases s <;> change Decidable (paley _ _) <;> infer_instance

/-- A signed three-edge path can connect any two Paley colours. -/
theorem paley_three_path : ∀ (a y : Fin 7) (sa sx sy : Bool), ∃ x r : Fin 7,
    incident sa a x ∧ incident sx x r ∧ incident sy y r := by
  intro a y sa sx sy
  have chooseX : ∀ (a y : Fin 7) (s : Bool), ∃ x, incident s a x ∧ x ≠ y := by
    decide +kernel
  obtain ⟨x, ha, hxy⟩ := chooseX a y sa
  obtain ⟨r, hx, hy⟩ := paley_extension.2 x y hxy sx sy
  exact ⟨x, r, ha, hx, hy⟩

end Seven
