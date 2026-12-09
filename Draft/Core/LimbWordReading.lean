module

public import Draft.Core.LimbWordCheck
public import Draft.Core.PentLimbReading

@[expose] public section

/-! # Reading the dense and scattered two-site certificates in a physical limb -/

namespace Seven.LimbMasks

theorem check_words (ds ws : Array Nat) (s : Fin 32) : Words.check ds ws s = checkRow ds ws s := by
  simp only [Words.check,checkRow,goodRow,pair,scatter,ThreeLimb.Words.two_eq]
  rfl

end Seven.LimbMasks
