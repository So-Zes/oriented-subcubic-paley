module

public import Draft.Core.ThetaBank
public import Draft.Core.LimbTable
public import Draft.Core.ThetaCover0
public import Draft.Core.ThetaCover1
public import Draft.Core.ThetaCover2
public import Draft.Core.ThetaCover3
public import Draft.Core.ThetaCover4
public import Draft.Core.ThetaCover5
public import Draft.Core.ThetaCover6
public import Draft.Core.ThetaCover7

@[expose] public section

/-! Read the checked products as extensions of the physical five-port chart. -/

namespace Seven.Theta.FiveMasks

private theorem center_eq : ∀ (s : Fin 8) (a b : Fin 7),
    (Words.center s).testBit (7*a.val+b.val) = LimbMasks.one s.val a b 0 := by decide +kernel

private theorem product_eq (s : Fin 8) (t u : Fin 32) :
    Words.product s (LimbMasks.scatteredTable t) (LimbMasks.denseTable u) =
      ext LimbMasks.library s t u := by
  simp only [Words.product,ext,center_eq]
  rfl

theorem coverage (s : Fin 8) (t u : Fin 32) : masks.plan (strategy (selected s t u)) &&&
    ext LimbMasks.library s t u = masks.plan (strategy (selected s t u)) := by
  rw [spectra,allowed_word,← product_eq]
  apply beq_iff_eq.1
  change Words.covered s t u = true
  fin_cases s
  · exact Words.cover0 t u
  · exact Words.cover1 t u
  · exact Words.cover2 t u
  · exact Words.cover3 t u
  · exact Words.cover4 t u
  · exact Words.cover5 t u
  · exact Words.cover6 t u
  · exact Words.cover7 t u

end Seven.Theta.FiveMasks
