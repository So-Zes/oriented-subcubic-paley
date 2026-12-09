module

public import Draft.Core.ThetaProducts

@[expose] public section

/-! All five-port strategy words for one short-limb orientation. -/

namespace Seven.Theta.FiveMasks.Words

theorem cover_2_0 : ∀ u : Fin 32, covered 2 0 u = true := by decide +kernel

theorem cover_2_1 : ∀ u : Fin 32, covered 2 1 u = true := by decide +kernel

theorem cover_2_2 : ∀ u : Fin 32, covered 2 2 u = true := by decide +kernel

theorem cover_2_3 : ∀ u : Fin 32, covered 2 3 u = true := by decide +kernel

theorem cover_2_4 : ∀ u : Fin 32, covered 2 4 u = true := by decide +kernel

theorem cover_2_5 : ∀ u : Fin 32, covered 2 5 u = true := by decide +kernel

theorem cover_2_6 : ∀ u : Fin 32, covered 2 6 u = true := by decide +kernel

theorem cover_2_7 : ∀ u : Fin 32, covered 2 7 u = true := by decide +kernel

theorem cover_2_8 : ∀ u : Fin 32, covered 2 8 u = true := by decide +kernel

theorem cover_2_9 : ∀ u : Fin 32, covered 2 9 u = true := by decide +kernel

theorem cover_2_10 : ∀ u : Fin 32, covered 2 10 u = true := by decide +kernel

theorem cover_2_11 : ∀ u : Fin 32, covered 2 11 u = true := by decide +kernel

theorem cover_2_12 : ∀ u : Fin 32, covered 2 12 u = true := by decide +kernel

theorem cover_2_13 : ∀ u : Fin 32, covered 2 13 u = true := by decide +kernel

theorem cover_2_14 : ∀ u : Fin 32, covered 2 14 u = true := by decide +kernel

theorem cover_2_15 : ∀ u : Fin 32, covered 2 15 u = true := by decide +kernel

theorem cover_2_16 : ∀ u : Fin 32, covered 2 16 u = true := by decide +kernel

theorem cover_2_17 : ∀ u : Fin 32, covered 2 17 u = true := by decide +kernel

theorem cover_2_18 : ∀ u : Fin 32, covered 2 18 u = true := by decide +kernel

theorem cover_2_19 : ∀ u : Fin 32, covered 2 19 u = true := by decide +kernel

theorem cover_2_20 : ∀ u : Fin 32, covered 2 20 u = true := by decide +kernel

theorem cover_2_21 : ∀ u : Fin 32, covered 2 21 u = true := by decide +kernel

theorem cover_2_22 : ∀ u : Fin 32, covered 2 22 u = true := by decide +kernel

theorem cover_2_23 : ∀ u : Fin 32, covered 2 23 u = true := by decide +kernel

theorem cover_2_24 : ∀ u : Fin 32, covered 2 24 u = true := by decide +kernel

theorem cover_2_25 : ∀ u : Fin 32, covered 2 25 u = true := by decide +kernel

theorem cover_2_26 : ∀ u : Fin 32, covered 2 26 u = true := by decide +kernel

theorem cover_2_27 : ∀ u : Fin 32, covered 2 27 u = true := by decide +kernel

theorem cover_2_28 : ∀ u : Fin 32, covered 2 28 u = true := by decide +kernel

theorem cover_2_29 : ∀ u : Fin 32, covered 2 29 u = true := by decide +kernel

theorem cover_2_30 : ∀ u : Fin 32, covered 2 30 u = true := by decide +kernel

theorem cover_2_31 : ∀ u : Fin 32, covered 2 31 u = true := by decide +kernel

theorem cover2 (t u : Fin 32) : covered 2 t u = true := by
  rcases sorted32 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_2_0 u
  · exact cover_2_1 u
  · exact cover_2_2 u
  · exact cover_2_3 u
  · exact cover_2_4 u
  · exact cover_2_5 u
  · exact cover_2_6 u
  · exact cover_2_7 u
  · exact cover_2_8 u
  · exact cover_2_9 u
  · exact cover_2_10 u
  · exact cover_2_11 u
  · exact cover_2_12 u
  · exact cover_2_13 u
  · exact cover_2_14 u
  · exact cover_2_15 u
  · exact cover_2_16 u
  · exact cover_2_17 u
  · exact cover_2_18 u
  · exact cover_2_19 u
  · exact cover_2_20 u
  · exact cover_2_21 u
  · exact cover_2_22 u
  · exact cover_2_23 u
  · exact cover_2_24 u
  · exact cover_2_25 u
  · exact cover_2_26 u
  · exact cover_2_27 u
  · exact cover_2_28 u
  · exact cover_2_29 u
  · exact cover_2_30 u
  · exact cover_2_31 u

end Seven.Theta.FiveMasks.Words
