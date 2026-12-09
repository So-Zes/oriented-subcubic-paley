module

public import Draft.Core.OverlapLayout5
public import Draft.Core.OverlapMasks5_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots5
open NamedQuery

def moves48 : Plan (Fin 5) := (.one ⟨some (1,0),[(2,4)]⟩)
def strategy48 : Checked layout palette where
  moves := moves48
  allowed := mask48
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves49 : Plan (Fin 5) := (.one ⟨some (0,1),[(2,3)]⟩)
def strategy49 : Checked layout palette where
  moves := moves49
  allowed := mask49
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves50 : Plan (Fin 5) := (.two (0,1) (3,4) ![(.dead 0),(.dead 1),(.dead 2)])
def strategy50 : Checked layout palette where
  moves := moves50
  allowed := mask50
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves51 : Plan (Fin 5) := (.one ⟨some (1,3),[(0,4)]⟩)
def strategy51 : Checked layout palette where
  moves := moves51
  allowed := mask51
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves52 : Plan (Fin 5) := (.one ⟨some (0,2),[(3,4)]⟩)
def strategy52 : Checked layout palette where
  moves := moves52
  allowed := mask52
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves53 : Plan (Fin 5) := (.one ⟨some (1,2),[(0,4)]⟩)
def strategy53 : Checked layout palette where
  moves := moves53
  allowed := mask53
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves54 : Plan (Fin 5) := (.two (0,2) (1,3) ![(.dead 3),(.dead 4),(.dead 5)])
def strategy54 : Checked layout palette where
  moves := moves54
  allowed := mask54
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots5
