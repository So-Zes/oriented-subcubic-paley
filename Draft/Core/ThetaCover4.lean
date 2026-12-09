module

public import Draft.Core.ThetaProducts

@[expose] public section

/-! All five-port strategy words for one short-limb orientation. -/

namespace Seven.Theta.FiveMasks.Words

theorem cover_4_0 : ∀ u : Fin 32, covered 4 0 u = true := by decide +kernel

theorem cover_4_1 : ∀ u : Fin 32, covered 4 1 u = true := by decide +kernel

theorem cover_4_2 : ∀ u : Fin 32, covered 4 2 u = true := by decide +kernel

theorem cover_4_3 : ∀ u : Fin 32, covered 4 3 u = true := by decide +kernel

theorem cover_4_4 : ∀ u : Fin 32, covered 4 4 u = true := by decide +kernel

theorem cover_4_5 : ∀ u : Fin 32, covered 4 5 u = true := by decide +kernel

theorem cover_4_6 : ∀ u : Fin 32, covered 4 6 u = true := by decide +kernel

theorem cover_4_7 : ∀ u : Fin 32, covered 4 7 u = true := by decide +kernel

theorem cover_4_8 : ∀ u : Fin 32, covered 4 8 u = true := by decide +kernel

theorem cover_4_9 : ∀ u : Fin 32, covered 4 9 u = true := by decide +kernel

theorem cover_4_10 : ∀ u : Fin 32, covered 4 10 u = true := by decide +kernel

theorem cover_4_11 : ∀ u : Fin 32, covered 4 11 u = true := by decide +kernel

theorem cover_4_12 : ∀ u : Fin 32, covered 4 12 u = true := by decide +kernel

theorem cover_4_13 : ∀ u : Fin 32, covered 4 13 u = true := by decide +kernel

theorem cover_4_14 : ∀ u : Fin 32, covered 4 14 u = true := by decide +kernel

theorem cover_4_15 : ∀ u : Fin 32, covered 4 15 u = true := by decide +kernel

theorem cover_4_16 : ∀ u : Fin 32, covered 4 16 u = true := by decide +kernel

theorem cover_4_17 : ∀ u : Fin 32, covered 4 17 u = true := by decide +kernel

theorem cover_4_18 : ∀ u : Fin 32, covered 4 18 u = true := by decide +kernel

theorem cover_4_19 : ∀ u : Fin 32, covered 4 19 u = true := by decide +kernel

theorem cover_4_20 : ∀ u : Fin 32, covered 4 20 u = true := by decide +kernel

theorem cover_4_21 : ∀ u : Fin 32, covered 4 21 u = true := by decide +kernel

theorem cover_4_22 : ∀ u : Fin 32, covered 4 22 u = true := by decide +kernel

theorem cover_4_23 : ∀ u : Fin 32, covered 4 23 u = true := by decide +kernel

theorem cover_4_24 : ∀ u : Fin 32, covered 4 24 u = true := by decide +kernel

theorem cover_4_25 : ∀ u : Fin 32, covered 4 25 u = true := by decide +kernel

theorem cover_4_26 : ∀ u : Fin 32, covered 4 26 u = true := by decide +kernel

theorem cover_4_27 : ∀ u : Fin 32, covered 4 27 u = true := by decide +kernel

theorem cover_4_28 : ∀ u : Fin 32, covered 4 28 u = true := by decide +kernel

theorem cover_4_29 : ∀ u : Fin 32, covered 4 29 u = true := by decide +kernel

theorem cover_4_30 : ∀ u : Fin 32, covered 4 30 u = true := by decide +kernel

theorem cover_4_31 : ∀ u : Fin 32, covered 4 31 u = true := by decide +kernel

theorem cover4 (t u : Fin 32) : covered 4 t u = true := by
  rcases sorted32 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_4_0 u
  · exact cover_4_1 u
  · exact cover_4_2 u
  · exact cover_4_3 u
  · exact cover_4_4 u
  · exact cover_4_5 u
  · exact cover_4_6 u
  · exact cover_4_7 u
  · exact cover_4_8 u
  · exact cover_4_9 u
  · exact cover_4_10 u
  · exact cover_4_11 u
  · exact cover_4_12 u
  · exact cover_4_13 u
  · exact cover_4_14 u
  · exact cover_4_15 u
  · exact cover_4_16 u
  · exact cover_4_17 u
  · exact cover_4_18 u
  · exact cover_4_19 u
  · exact cover_4_20 u
  · exact cover_4_21 u
  · exact cover_4_22 u
  · exact cover_4_23 u
  · exact cover_4_24 u
  · exact cover_4_25 u
  · exact cover_4_26 u
  · exact cover_4_27 u
  · exact cover_4_28 u
  · exact cover_4_29 u
  · exact cover_4_30 u
  · exact cover_4_31 u

end Seven.Theta.FiveMasks.Words
