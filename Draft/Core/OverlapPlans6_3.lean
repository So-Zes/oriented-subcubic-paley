module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves48 : Plan (Fin 6) := (.one ⟨none,[(0,3),(2,5)]⟩)
def strategy48 : Checked layout palette where
  moves := moves48
  allowed := mask48
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves49 : Plan (Fin 6) := (.one ⟨none,[(2,4),(3,5)]⟩)
def strategy49 : Checked layout palette where
  moves := moves49
  allowed := mask49
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves50 : Plan (Fin 6) := (.one ⟨none,[(1,3),(2,4)]⟩)
def strategy50 : Checked layout palette where
  moves := moves50
  allowed := mask50
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves51 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (0,1),[]⟩),(.dead 0),(.dead 1)])
def strategy51 : Checked layout palette where
  moves := moves51
  allowed := mask51
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves52 : Plan (Fin 6) := (.one ⟨none,[(1,4),(2,3)]⟩)
def strategy52 : Checked layout palette where
  moves := moves52
  allowed := mask52
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves53 : Plan (Fin 6) := (.one ⟨none,[(2,5)]⟩)
def strategy53 : Checked layout palette where
  moves := moves53
  allowed := mask53
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves54 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (2,1),[]⟩),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy54 : Checked layout palette where
  moves := moves54
  allowed := mask54
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves55 : Plan (Fin 6) := (.one ⟨some (3,4),[(2,5)]⟩)
def strategy55 : Checked layout palette where
  moves := moves55
  allowed := mask55
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves56 : Plan (Fin 6) := (.one ⟨none,[(1,5)]⟩)
def strategy56 : Checked layout palette where
  moves := moves56
  allowed := mask56
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves57 : Plan (Fin 6) := (.one ⟨none,[(2,3)]⟩)
def strategy57 : Checked layout palette where
  moves := moves57
  allowed := mask57
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves58 : Plan (Fin 6) := (.one ⟨some (0,1),[(2,4)]⟩)
def strategy58 : Checked layout palette where
  moves := moves58
  allowed := mask58
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves59 : Plan (Fin 6) := (.one ⟨some (0,1),[(3,4)]⟩)
def strategy59 : Checked layout palette where
  moves := moves59
  allowed := mask59
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves60 : Plan (Fin 6) := (.one ⟨none,[(0,5),(1,2)]⟩)
def strategy60 : Checked layout palette where
  moves := moves60
  allowed := mask60
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves61 : Plan (Fin 6) := (.one ⟨some (1,2),[]⟩)
def strategy61 : Checked layout palette where
  moves := moves61
  allowed := mask61
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves62 : Plan (Fin 6) := (.one ⟨none,[(1,3)]⟩)
def strategy62 : Checked layout palette where
  moves := moves62
  allowed := mask62
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves63 : Plan (Fin 6) := (.one ⟨none,[(1,4)]⟩)
def strategy63 : Checked layout palette where
  moves := moves63
  allowed := mask63
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
