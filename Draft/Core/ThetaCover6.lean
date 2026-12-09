module

public import Draft.Core.ThetaProducts

@[expose] public section

/-! All five-port strategy words for one short-limb orientation. -/

namespace Seven.Theta.FiveMasks.Words

theorem cover_6_0 : ∀ u : Fin 32, covered 6 0 u = true := by decide +kernel

theorem cover_6_1 : ∀ u : Fin 32, covered 6 1 u = true := by decide +kernel

theorem cover_6_2 : ∀ u : Fin 32, covered 6 2 u = true := by decide +kernel

theorem cover_6_3 : ∀ u : Fin 32, covered 6 3 u = true := by decide +kernel

theorem cover_6_4 : ∀ u : Fin 32, covered 6 4 u = true := by decide +kernel

theorem cover_6_5 : ∀ u : Fin 32, covered 6 5 u = true := by decide +kernel

theorem cover_6_6 : ∀ u : Fin 32, covered 6 6 u = true := by decide +kernel

theorem cover_6_7 : ∀ u : Fin 32, covered 6 7 u = true := by decide +kernel

theorem cover_6_8 : ∀ u : Fin 32, covered 6 8 u = true := by decide +kernel

theorem cover_6_9 : ∀ u : Fin 32, covered 6 9 u = true := by decide +kernel

theorem cover_6_10 : ∀ u : Fin 32, covered 6 10 u = true := by decide +kernel

theorem cover_6_11 : ∀ u : Fin 32, covered 6 11 u = true := by decide +kernel

theorem cover_6_12 : ∀ u : Fin 32, covered 6 12 u = true := by decide +kernel

theorem cover_6_13 : ∀ u : Fin 32, covered 6 13 u = true := by decide +kernel

theorem cover_6_14 : ∀ u : Fin 32, covered 6 14 u = true := by decide +kernel

theorem cover_6_15 : ∀ u : Fin 32, covered 6 15 u = true := by decide +kernel

theorem cover_6_16 : ∀ u : Fin 32, covered 6 16 u = true := by decide +kernel

theorem cover_6_17 : ∀ u : Fin 32, covered 6 17 u = true := by decide +kernel

theorem cover_6_18 : ∀ u : Fin 32, covered 6 18 u = true := by decide +kernel

theorem cover_6_19 : ∀ u : Fin 32, covered 6 19 u = true := by decide +kernel

theorem cover_6_20 : ∀ u : Fin 32, covered 6 20 u = true := by decide +kernel

theorem cover_6_21 : ∀ u : Fin 32, covered 6 21 u = true := by decide +kernel

theorem cover_6_22 : ∀ u : Fin 32, covered 6 22 u = true := by decide +kernel

theorem cover_6_23 : ∀ u : Fin 32, covered 6 23 u = true := by decide +kernel

theorem cover_6_24 : ∀ u : Fin 32, covered 6 24 u = true := by decide +kernel

theorem cover_6_25 : ∀ u : Fin 32, covered 6 25 u = true := by decide +kernel

theorem cover_6_26 : ∀ u : Fin 32, covered 6 26 u = true := by decide +kernel

theorem cover_6_27 : ∀ u : Fin 32, covered 6 27 u = true := by decide +kernel

theorem cover_6_28 : ∀ u : Fin 32, covered 6 28 u = true := by decide +kernel

theorem cover_6_29 : ∀ u : Fin 32, covered 6 29 u = true := by decide +kernel

theorem cover_6_30 : ∀ u : Fin 32, covered 6 30 u = true := by decide +kernel

theorem cover_6_31 : ∀ u : Fin 32, covered 6 31 u = true := by decide +kernel

theorem cover6 (t u : Fin 32) : covered 6 t u = true := by
  rcases sorted32 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_6_0 u
  · exact cover_6_1 u
  · exact cover_6_2 u
  · exact cover_6_3 u
  · exact cover_6_4 u
  · exact cover_6_5 u
  · exact cover_6_6 u
  · exact cover_6_7 u
  · exact cover_6_8 u
  · exact cover_6_9 u
  · exact cover_6_10 u
  · exact cover_6_11 u
  · exact cover_6_12 u
  · exact cover_6_13 u
  · exact cover_6_14 u
  · exact cover_6_15 u
  · exact cover_6_16 u
  · exact cover_6_17 u
  · exact cover_6_18 u
  · exact cover_6_19 u
  · exact cover_6_20 u
  · exact cover_6_21 u
  · exact cover_6_22 u
  · exact cover_6_23 u
  · exact cover_6_24 u
  · exact cover_6_25 u
  · exact cover_6_26 u
  · exact cover_6_27 u
  · exact cover_6_28 u
  · exact cover_6_29 u
  · exact cover_6_30 u
  · exact cover_6_31 u

end Seven.Theta.FiveMasks.Words
