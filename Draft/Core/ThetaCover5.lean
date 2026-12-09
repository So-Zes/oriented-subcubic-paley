module

public import Draft.Core.ThetaProducts

@[expose] public section

/-! All five-port strategy words for one short-limb orientation. -/

namespace Seven.Theta.FiveMasks.Words

theorem cover_5_0 : ∀ u : Fin 32, covered 5 0 u = true := by decide +kernel

theorem cover_5_1 : ∀ u : Fin 32, covered 5 1 u = true := by decide +kernel

theorem cover_5_2 : ∀ u : Fin 32, covered 5 2 u = true := by decide +kernel

theorem cover_5_3 : ∀ u : Fin 32, covered 5 3 u = true := by decide +kernel

theorem cover_5_4 : ∀ u : Fin 32, covered 5 4 u = true := by decide +kernel

theorem cover_5_5 : ∀ u : Fin 32, covered 5 5 u = true := by decide +kernel

theorem cover_5_6 : ∀ u : Fin 32, covered 5 6 u = true := by decide +kernel

theorem cover_5_7 : ∀ u : Fin 32, covered 5 7 u = true := by decide +kernel

theorem cover_5_8 : ∀ u : Fin 32, covered 5 8 u = true := by decide +kernel

theorem cover_5_9 : ∀ u : Fin 32, covered 5 9 u = true := by decide +kernel

theorem cover_5_10 : ∀ u : Fin 32, covered 5 10 u = true := by decide +kernel

theorem cover_5_11 : ∀ u : Fin 32, covered 5 11 u = true := by decide +kernel

theorem cover_5_12 : ∀ u : Fin 32, covered 5 12 u = true := by decide +kernel

theorem cover_5_13 : ∀ u : Fin 32, covered 5 13 u = true := by decide +kernel

theorem cover_5_14 : ∀ u : Fin 32, covered 5 14 u = true := by decide +kernel

theorem cover_5_15 : ∀ u : Fin 32, covered 5 15 u = true := by decide +kernel

theorem cover_5_16 : ∀ u : Fin 32, covered 5 16 u = true := by decide +kernel

theorem cover_5_17 : ∀ u : Fin 32, covered 5 17 u = true := by decide +kernel

theorem cover_5_18 : ∀ u : Fin 32, covered 5 18 u = true := by decide +kernel

theorem cover_5_19 : ∀ u : Fin 32, covered 5 19 u = true := by decide +kernel

theorem cover_5_20 : ∀ u : Fin 32, covered 5 20 u = true := by decide +kernel

theorem cover_5_21 : ∀ u : Fin 32, covered 5 21 u = true := by decide +kernel

theorem cover_5_22 : ∀ u : Fin 32, covered 5 22 u = true := by decide +kernel

theorem cover_5_23 : ∀ u : Fin 32, covered 5 23 u = true := by decide +kernel

theorem cover_5_24 : ∀ u : Fin 32, covered 5 24 u = true := by decide +kernel

theorem cover_5_25 : ∀ u : Fin 32, covered 5 25 u = true := by decide +kernel

theorem cover_5_26 : ∀ u : Fin 32, covered 5 26 u = true := by decide +kernel

theorem cover_5_27 : ∀ u : Fin 32, covered 5 27 u = true := by decide +kernel

theorem cover_5_28 : ∀ u : Fin 32, covered 5 28 u = true := by decide +kernel

theorem cover_5_29 : ∀ u : Fin 32, covered 5 29 u = true := by decide +kernel

theorem cover_5_30 : ∀ u : Fin 32, covered 5 30 u = true := by decide +kernel

theorem cover_5_31 : ∀ u : Fin 32, covered 5 31 u = true := by decide +kernel

theorem cover5 (t u : Fin 32) : covered 5 t u = true := by
  rcases sorted32 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_5_0 u
  · exact cover_5_1 u
  · exact cover_5_2 u
  · exact cover_5_3 u
  · exact cover_5_4 u
  · exact cover_5_5 u
  · exact cover_5_6 u
  · exact cover_5_7 u
  · exact cover_5_8 u
  · exact cover_5_9 u
  · exact cover_5_10 u
  · exact cover_5_11 u
  · exact cover_5_12 u
  · exact cover_5_13 u
  · exact cover_5_14 u
  · exact cover_5_15 u
  · exact cover_5_16 u
  · exact cover_5_17 u
  · exact cover_5_18 u
  · exact cover_5_19 u
  · exact cover_5_20 u
  · exact cover_5_21 u
  · exact cover_5_22 u
  · exact cover_5_23 u
  · exact cover_5_24 u
  · exact cover_5_25 u
  · exact cover_5_26 u
  · exact cover_5_27 u
  · exact cover_5_28 u
  · exact cover_5_29 u
  · exact cover_5_30 u
  · exact cover_5_31 u

end Seven.Theta.FiveMasks.Words
