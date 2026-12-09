module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_3

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves448 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(4,5)]⟩),(.dead 1)])
def strategy448 : Checked layout palette where
  moves := moves448
  allowed := mask448
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
