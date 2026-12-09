module

public import Draft.Core.ThetaProducts

@[expose] public section

/-! All five-port strategy words for one short-limb orientation. -/

namespace Seven.Theta.FiveMasks.Words

theorem cover_3_0 : ∀ u : Fin 32, covered 3 0 u = true := by decide +kernel

theorem cover_3_1 : ∀ u : Fin 32, covered 3 1 u = true := by decide +kernel

theorem cover_3_2 : ∀ u : Fin 32, covered 3 2 u = true := by decide +kernel

theorem cover_3_3 : ∀ u : Fin 32, covered 3 3 u = true := by decide +kernel

theorem cover_3_4 : ∀ u : Fin 32, covered 3 4 u = true := by decide +kernel

theorem cover_3_5 : ∀ u : Fin 32, covered 3 5 u = true := by decide +kernel

theorem cover_3_6 : ∀ u : Fin 32, covered 3 6 u = true := by decide +kernel

theorem cover_3_7 : ∀ u : Fin 32, covered 3 7 u = true := by decide +kernel

theorem cover_3_8 : ∀ u : Fin 32, covered 3 8 u = true := by decide +kernel

theorem cover_3_9 : ∀ u : Fin 32, covered 3 9 u = true := by decide +kernel

theorem cover_3_10 : ∀ u : Fin 32, covered 3 10 u = true := by decide +kernel

theorem cover_3_11 : ∀ u : Fin 32, covered 3 11 u = true := by decide +kernel

theorem cover_3_12 : ∀ u : Fin 32, covered 3 12 u = true := by decide +kernel

theorem cover_3_13 : ∀ u : Fin 32, covered 3 13 u = true := by decide +kernel

theorem cover_3_14 : ∀ u : Fin 32, covered 3 14 u = true := by decide +kernel

theorem cover_3_15 : ∀ u : Fin 32, covered 3 15 u = true := by decide +kernel

theorem cover_3_16 : ∀ u : Fin 32, covered 3 16 u = true := by decide +kernel

theorem cover_3_17 : ∀ u : Fin 32, covered 3 17 u = true := by decide +kernel

theorem cover_3_18 : ∀ u : Fin 32, covered 3 18 u = true := by decide +kernel

theorem cover_3_19 : ∀ u : Fin 32, covered 3 19 u = true := by decide +kernel

theorem cover_3_20 : ∀ u : Fin 32, covered 3 20 u = true := by decide +kernel

theorem cover_3_21 : ∀ u : Fin 32, covered 3 21 u = true := by decide +kernel

theorem cover_3_22 : ∀ u : Fin 32, covered 3 22 u = true := by decide +kernel

theorem cover_3_23 : ∀ u : Fin 32, covered 3 23 u = true := by decide +kernel

theorem cover_3_24 : ∀ u : Fin 32, covered 3 24 u = true := by decide +kernel

theorem cover_3_25 : ∀ u : Fin 32, covered 3 25 u = true := by decide +kernel

theorem cover_3_26 : ∀ u : Fin 32, covered 3 26 u = true := by decide +kernel

theorem cover_3_27 : ∀ u : Fin 32, covered 3 27 u = true := by decide +kernel

theorem cover_3_28 : ∀ u : Fin 32, covered 3 28 u = true := by decide +kernel

theorem cover_3_29 : ∀ u : Fin 32, covered 3 29 u = true := by decide +kernel

theorem cover_3_30 : ∀ u : Fin 32, covered 3 30 u = true := by decide +kernel

theorem cover_3_31 : ∀ u : Fin 32, covered 3 31 u = true := by decide +kernel

theorem cover3 (t u : Fin 32) : covered 3 t u = true := by
  rcases sorted32 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_3_0 u
  · exact cover_3_1 u
  · exact cover_3_2 u
  · exact cover_3_3 u
  · exact cover_3_4 u
  · exact cover_3_5 u
  · exact cover_3_6 u
  · exact cover_3_7 u
  · exact cover_3_8 u
  · exact cover_3_9 u
  · exact cover_3_10 u
  · exact cover_3_11 u
  · exact cover_3_12 u
  · exact cover_3_13 u
  · exact cover_3_14 u
  · exact cover_3_15 u
  · exact cover_3_16 u
  · exact cover_3_17 u
  · exact cover_3_18 u
  · exact cover_3_19 u
  · exact cover_3_20 u
  · exact cover_3_21 u
  · exact cover_3_22 u
  · exact cover_3_23 u
  · exact cover_3_24 u
  · exact cover_3_25 u
  · exact cover_3_26 u
  · exact cover_3_27 u
  · exact cover_3_28 u
  · exact cover_3_29 u
  · exact cover_3_30 u
  · exact cover_3_31 u

end Seven.Theta.FiveMasks.Words
