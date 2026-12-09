module

public import Draft.Lemmas.L02_Paley

@[expose] public section

namespace Seven

local instance spliceDecidable : DecidableRel paley := fun a b => by
  unfold paley
  infer_instance

local instance spliceIncident (s : Bool) (a b : Fin 7) : Decidable (incident s a b) := by
  cases s <;> change Decidable (paley _ _) <;> infer_instance

/-- Restore two vertices next to a deleted anchor. The two arcs at the farther
vertex determine whether to pair its neighbours together or to pair one across. -/
theorem paley_splice (a b y : Fin 7) (sa sb sx sy : Bool)
    (pairing : if sa = sb then incident (!sa) a y else incident (!sa) a b) :
    ∃ x r : Fin 7, incident sa a x ∧ incident sb b x ∧
      incident sx x r ∧ incident sy y r := by
  have chooseX : ∀ (a b y : Fin 7) (sa sb : Bool),
      (if sa = sb then incident (!sa) a y else incident (!sa) a b) →
      ∃ x, incident sa a x ∧ incident sb b x ∧ x ≠ y := by decide +kernel
  obtain ⟨x, ha, hb, hxy⟩ := chooseX _ _ _ _ _ pairing
  obtain ⟨r, hx, hy⟩ := paley_extension.2 x y hxy sx sy
  exact ⟨x, r, ha, hb, hx, hy⟩

end Seven
