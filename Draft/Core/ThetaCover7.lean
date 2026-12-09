module

public import Draft.Core.ThetaProducts

@[expose] public section

/-! All five-port strategy words for one short-limb orientation. -/

namespace Seven.Theta.FiveMasks.Words

theorem cover_7_0 : ∀ u : Fin 32, covered 7 0 u = true := by decide +kernel

theorem cover_7_1 : ∀ u : Fin 32, covered 7 1 u = true := by decide +kernel

theorem cover_7_2 : ∀ u : Fin 32, covered 7 2 u = true := by decide +kernel

theorem cover_7_3 : ∀ u : Fin 32, covered 7 3 u = true := by decide +kernel

theorem cover_7_4 : ∀ u : Fin 32, covered 7 4 u = true := by decide +kernel

theorem cover_7_5 : ∀ u : Fin 32, covered 7 5 u = true := by decide +kernel

theorem cover_7_6 : ∀ u : Fin 32, covered 7 6 u = true := by decide +kernel

theorem cover_7_7 : ∀ u : Fin 32, covered 7 7 u = true := by decide +kernel

theorem cover_7_8 : ∀ u : Fin 32, covered 7 8 u = true := by decide +kernel

theorem cover_7_9 : ∀ u : Fin 32, covered 7 9 u = true := by decide +kernel

theorem cover_7_10 : ∀ u : Fin 32, covered 7 10 u = true := by decide +kernel

theorem cover_7_11 : ∀ u : Fin 32, covered 7 11 u = true := by decide +kernel

theorem cover_7_12 : ∀ u : Fin 32, covered 7 12 u = true := by decide +kernel

theorem cover_7_13 : ∀ u : Fin 32, covered 7 13 u = true := by decide +kernel

theorem cover_7_14 : ∀ u : Fin 32, covered 7 14 u = true := by decide +kernel

theorem cover_7_15 : ∀ u : Fin 32, covered 7 15 u = true := by decide +kernel

theorem cover_7_16 : ∀ u : Fin 32, covered 7 16 u = true := by decide +kernel

theorem cover_7_17 : ∀ u : Fin 32, covered 7 17 u = true := by decide +kernel

theorem cover_7_18 : ∀ u : Fin 32, covered 7 18 u = true := by decide +kernel

theorem cover_7_19 : ∀ u : Fin 32, covered 7 19 u = true := by decide +kernel

theorem cover_7_20 : ∀ u : Fin 32, covered 7 20 u = true := by decide +kernel

theorem cover_7_21 : ∀ u : Fin 32, covered 7 21 u = true := by decide +kernel

theorem cover_7_22 : ∀ u : Fin 32, covered 7 22 u = true := by decide +kernel

theorem cover_7_23 : ∀ u : Fin 32, covered 7 23 u = true := by decide +kernel

theorem cover_7_24 : ∀ u : Fin 32, covered 7 24 u = true := by decide +kernel

theorem cover_7_25 : ∀ u : Fin 32, covered 7 25 u = true := by decide +kernel

theorem cover_7_26 : ∀ u : Fin 32, covered 7 26 u = true := by decide +kernel

theorem cover_7_27 : ∀ u : Fin 32, covered 7 27 u = true := by decide +kernel

theorem cover_7_28 : ∀ u : Fin 32, covered 7 28 u = true := by decide +kernel

theorem cover_7_29 : ∀ u : Fin 32, covered 7 29 u = true := by decide +kernel

theorem cover_7_30 : ∀ u : Fin 32, covered 7 30 u = true := by decide +kernel

theorem cover_7_31 : ∀ u : Fin 32, covered 7 31 u = true := by decide +kernel

theorem cover7 (t u : Fin 32) : covered 7 t u = true := by
  rcases sorted32 t with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_7_0 u
  · exact cover_7_1 u
  · exact cover_7_2 u
  · exact cover_7_3 u
  · exact cover_7_4 u
  · exact cover_7_5 u
  · exact cover_7_6 u
  · exact cover_7_7 u
  · exact cover_7_8 u
  · exact cover_7_9 u
  · exact cover_7_10 u
  · exact cover_7_11 u
  · exact cover_7_12 u
  · exact cover_7_13 u
  · exact cover_7_14 u
  · exact cover_7_15 u
  · exact cover_7_16 u
  · exact cover_7_17 u
  · exact cover_7_18 u
  · exact cover_7_19 u
  · exact cover_7_20 u
  · exact cover_7_21 u
  · exact cover_7_22 u
  · exact cover_7_23 u
  · exact cover_7_24 u
  · exact cover_7_25 u
  · exact cover_7_26 u
  · exact cover_7_27 u
  · exact cover_7_28 u
  · exact cover_7_29 u
  · exact cover_7_30 u
  · exact cover_7_31 u

end Seven.Theta.FiveMasks.Words
