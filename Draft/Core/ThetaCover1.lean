module

public import Draft.Core.ThetaProducts

@[expose] public section

/-! All five-port strategy words for one short-limb orientation. -/

namespace Seven.Theta.FiveMasks.Words

theorem cover_1_0 : ∀ u : Fin 32, covered 1 0 u = true := by decide +kernel

theorem cover_1_1 : ∀ u : Fin 32, covered 1 1 u = true := by decide +kernel

theorem cover_1_2 : ∀ u : Fin 32, covered 1 2 u = true := by decide +kernel

theorem cover_1_3 : ∀ u : Fin 32, covered 1 3 u = true := by decide +kernel

theorem cover_1_4 : ∀ u : Fin 32, covered 1 4 u = true := by decide +kernel

theorem cover_1_5 : ∀ u : Fin 32, covered 1 5 u = true := by decide +kernel

theorem cover_1_6 : ∀ u : Fin 32, covered 1 6 u = true := by decide +kernel

theorem cover_1_7 : ∀ u : Fin 32, covered 1 7 u = true := by decide +kernel

theorem cover_1_8 : ∀ u : Fin 32, covered 1 8 u = true := by decide +kernel

theorem cover_1_9 : ∀ u : Fin 32, covered 1 9 u = true := by decide +kernel

theorem cover_1_10 : ∀ u : Fin 32, covered 1 10 u = true := by decide +kernel

theorem cover_1_11 : ∀ u : Fin 32, covered 1 11 u = true := by decide +kernel

theorem cover_1_12 : ∀ u : Fin 32, covered 1 12 u = true := by decide +kernel

theorem cover_1_13 : ∀ u : Fin 32, covered 1 13 u = true := by decide +kernel

theorem cover_1_14 : ∀ u : Fin 32, covered 1 14 u = true := by decide +kernel

theorem cover_1_15 : ∀ u : Fin 32, covered 1 15 u = true := by decide +kernel

theorem cover_1_16 : ∀ u : Fin 32, covered 1 16 u = true := by decide +kernel

theorem cover_1_17 : ∀ u : Fin 32, covered 1 17 u = true := by decide +kernel

theorem cover_1_18 : ∀ u : Fin 32, covered 1 18 u = true := by decide +kernel

theorem cover_1_19 : ∀ u : Fin 32, covered 1 19 u = true := by decide +kernel

theorem cover_1_20 : ∀ u : Fin 32, covered 1 20 u = true := by decide +kernel

theorem cover_1_21 : ∀ u : Fin 32, covered 1 21 u = true := by decide +kernel

theorem cover_1_22 : ∀ u : Fin 32, covered 1 22 u = true := by decide +kernel

theorem cover_1_23 : ∀ u : Fin 32, covered 1 23 u = true := by decide +kernel

theorem cover_1_24 : ∀ u : Fin 32, covered 1 24 u = true := by decide +kernel

theorem cover_1_25 : ∀ u : Fin 32, covered 1 25 u = true := by decide +kernel

theorem cover_1_26 : ∀ u : Fin 32, covered 1 26 u = true := by decide +kernel

theorem cover_1_27 : ∀ u : Fin 32, covered 1 27 u = true := by decide +kernel

theorem cover_1_28 : ∀ u : Fin 32, covered 1 28 u = true := by decide +kernel

theorem cover_1_29 : ∀ u : Fin 32, covered 1 29 u = true := by decide +kernel

theorem cover_1_30 : ∀ u : Fin 32, covered 1 30 u = true := by decide +kernel

theorem cover_1_31 : ∀ u : Fin 32, covered 1 31 u = true := by decide +kernel

theorem cover1 (t u : Fin 32) : covered 1 t u = true := by
  rcases sorted32 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_1_0 u
  · exact cover_1_1 u
  · exact cover_1_2 u
  · exact cover_1_3 u
  · exact cover_1_4 u
  · exact cover_1_5 u
  · exact cover_1_6 u
  · exact cover_1_7 u
  · exact cover_1_8 u
  · exact cover_1_9 u
  · exact cover_1_10 u
  · exact cover_1_11 u
  · exact cover_1_12 u
  · exact cover_1_13 u
  · exact cover_1_14 u
  · exact cover_1_15 u
  · exact cover_1_16 u
  · exact cover_1_17 u
  · exact cover_1_18 u
  · exact cover_1_19 u
  · exact cover_1_20 u
  · exact cover_1_21 u
  · exact cover_1_22 u
  · exact cover_1_23 u
  · exact cover_1_24 u
  · exact cover_1_25 u
  · exact cover_1_26 u
  · exact cover_1_27 u
  · exact cover_1_28 u
  · exact cover_1_29 u
  · exact cover_1_30 u
  · exact cover_1_31 u

end Seven.Theta.FiveMasks.Words
