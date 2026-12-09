module

public import Draft.Core.ThetaProducts

@[expose] public section

/-! All five-port strategy words for one short-limb orientation. -/

namespace Seven.Theta.FiveMasks.Words

theorem cover_0_0 : ∀ u : Fin 32, covered 0 0 u = true := by decide +kernel

theorem cover_0_1 : ∀ u : Fin 32, covered 0 1 u = true := by decide +kernel

theorem cover_0_2 : ∀ u : Fin 32, covered 0 2 u = true := by decide +kernel

theorem cover_0_3 : ∀ u : Fin 32, covered 0 3 u = true := by decide +kernel

theorem cover_0_4 : ∀ u : Fin 32, covered 0 4 u = true := by decide +kernel

theorem cover_0_5 : ∀ u : Fin 32, covered 0 5 u = true := by decide +kernel

theorem cover_0_6 : ∀ u : Fin 32, covered 0 6 u = true := by decide +kernel

theorem cover_0_7 : ∀ u : Fin 32, covered 0 7 u = true := by decide +kernel

theorem cover_0_8 : ∀ u : Fin 32, covered 0 8 u = true := by decide +kernel

theorem cover_0_9 : ∀ u : Fin 32, covered 0 9 u = true := by decide +kernel

theorem cover_0_10 : ∀ u : Fin 32, covered 0 10 u = true := by decide +kernel

theorem cover_0_11 : ∀ u : Fin 32, covered 0 11 u = true := by decide +kernel

theorem cover_0_12 : ∀ u : Fin 32, covered 0 12 u = true := by decide +kernel

theorem cover_0_13 : ∀ u : Fin 32, covered 0 13 u = true := by decide +kernel

theorem cover_0_14 : ∀ u : Fin 32, covered 0 14 u = true := by decide +kernel

theorem cover_0_15 : ∀ u : Fin 32, covered 0 15 u = true := by decide +kernel

theorem cover_0_16 : ∀ u : Fin 32, covered 0 16 u = true := by decide +kernel

theorem cover_0_17 : ∀ u : Fin 32, covered 0 17 u = true := by decide +kernel

theorem cover_0_18 : ∀ u : Fin 32, covered 0 18 u = true := by decide +kernel

theorem cover_0_19 : ∀ u : Fin 32, covered 0 19 u = true := by decide +kernel

theorem cover_0_20 : ∀ u : Fin 32, covered 0 20 u = true := by decide +kernel

theorem cover_0_21 : ∀ u : Fin 32, covered 0 21 u = true := by decide +kernel

theorem cover_0_22 : ∀ u : Fin 32, covered 0 22 u = true := by decide +kernel

theorem cover_0_23 : ∀ u : Fin 32, covered 0 23 u = true := by decide +kernel

theorem cover_0_24 : ∀ u : Fin 32, covered 0 24 u = true := by decide +kernel

theorem cover_0_25 : ∀ u : Fin 32, covered 0 25 u = true := by decide +kernel

theorem cover_0_26 : ∀ u : Fin 32, covered 0 26 u = true := by decide +kernel

theorem cover_0_27 : ∀ u : Fin 32, covered 0 27 u = true := by decide +kernel

theorem cover_0_28 : ∀ u : Fin 32, covered 0 28 u = true := by decide +kernel

theorem cover_0_29 : ∀ u : Fin 32, covered 0 29 u = true := by decide +kernel

theorem cover_0_30 : ∀ u : Fin 32, covered 0 30 u = true := by decide +kernel

theorem cover_0_31 : ∀ u : Fin 32, covered 0 31 u = true := by decide +kernel

theorem cover0 (t u : Fin 32) : covered 0 t u = true := by
  rcases sorted32 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_0_0 u
  · exact cover_0_1 u
  · exact cover_0_2 u
  · exact cover_0_3 u
  · exact cover_0_4 u
  · exact cover_0_5 u
  · exact cover_0_6 u
  · exact cover_0_7 u
  · exact cover_0_8 u
  · exact cover_0_9 u
  · exact cover_0_10 u
  · exact cover_0_11 u
  · exact cover_0_12 u
  · exact cover_0_13 u
  · exact cover_0_14 u
  · exact cover_0_15 u
  · exact cover_0_16 u
  · exact cover_0_17 u
  · exact cover_0_18 u
  · exact cover_0_19 u
  · exact cover_0_20 u
  · exact cover_0_21 u
  · exact cover_0_22 u
  · exact cover_0_23 u
  · exact cover_0_24 u
  · exact cover_0_25 u
  · exact cover_0_26 u
  · exact cover_0_27 u
  · exact cover_0_28 u
  · exact cover_0_29 u
  · exact cover_0_30 u
  · exact cover_0_31 u

end Seven.Theta.FiveMasks.Words
