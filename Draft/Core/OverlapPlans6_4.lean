module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves64 : Plan (Fin 6) := (.one ⟨none,[(0,2),(4,5)]⟩)
def strategy64 : Checked layout palette where
  moves := moves64
  allowed := mask64
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves65 : Plan (Fin 6) := (.one ⟨none,[(0,3),(4,5)]⟩)
def strategy65 : Checked layout palette where
  moves := moves65
  allowed := mask65
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves66 : Plan (Fin 6) := (.one ⟨none,[(0,2),(1,4)]⟩)
def strategy66 : Checked layout palette where
  moves := moves66
  allowed := mask66
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves67 : Plan (Fin 6) := (.one ⟨none,[(0,2),(1,5)]⟩)
def strategy67 : Checked layout palette where
  moves := moves67
  allowed := mask67
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves68 : Plan (Fin 6) := (.one ⟨none,[(4,5)]⟩)
def strategy68 : Checked layout palette where
  moves := moves68
  allowed := mask68
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves69 : Plan (Fin 6) := (.one ⟨none,[(0,5),(3,4)]⟩)
def strategy69 : Checked layout palette where
  moves := moves69
  allowed := mask69
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves70 : Plan (Fin 6) := (.one ⟨none,[(0,2),(3,4)]⟩)
def strategy70 : Checked layout palette where
  moves := moves70
  allowed := mask70
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves71 : Plan (Fin 6) := (.one ⟨none,[(0,1),(2,4),(3,5)]⟩)
def strategy71 : Checked layout palette where
  moves := moves71
  allowed := mask71
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves72 : Plan (Fin 6) := (.one ⟨none,[(0,3),(1,2)]⟩)
def strategy72 : Checked layout palette where
  moves := moves72
  allowed := mask72
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves73 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨none,[(0,1)]⟩),(.dead 0),(.dead 1)])
def strategy73 : Checked layout palette where
  moves := moves73
  allowed := mask73
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves74 : Plan (Fin 6) := (.one ⟨some (0,1),[(3,5)]⟩)
def strategy74 : Checked layout palette where
  moves := moves74
  allowed := mask74
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves75 : Plan (Fin 6) := (.one ⟨some (2,0),[(1,4)]⟩)
def strategy75 : Checked layout palette where
  moves := moves75
  allowed := mask75
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves76 : Plan (Fin 6) := (.one ⟨none,[(0,3),(2,4)]⟩)
def strategy76 : Checked layout palette where
  moves := moves76
  allowed := mask76
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves77 : Plan (Fin 6) := (.one ⟨some (4,5),[(0,3)]⟩)
def strategy77 : Checked layout palette where
  moves := moves77
  allowed := mask77
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves78 : Plan (Fin 6) := (.one ⟨none,[(0,4),(3,5)]⟩)
def strategy78 : Checked layout palette where
  moves := moves78
  allowed := mask78
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves79 : Plan (Fin 6) := (.one ⟨some (1,2),[(0,5)]⟩)
def strategy79 : Checked layout palette where
  moves := moves79
  allowed := mask79
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
