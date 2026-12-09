module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves80 : Plan (Fin 6) := (.one ⟨some (3,4),[(1,5)]⟩)
def strategy80 : Checked layout palette where
  moves := moves80
  allowed := mask80
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves81 : Plan (Fin 6) := (.one ⟨none,[(1,5),(2,3)]⟩)
def strategy81 : Checked layout palette where
  moves := moves81
  allowed := mask81
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves82 : Plan (Fin 6) := (.one ⟨none,[(0,4),(1,3),(2,5)]⟩)
def strategy82 : Checked layout palette where
  moves := moves82
  allowed := mask82
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves83 : Plan (Fin 6) := (.one ⟨none,[(0,1),(2,5)]⟩)
def strategy83 : Checked layout palette where
  moves := moves83
  allowed := mask83
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves84 : Plan (Fin 6) := (.one ⟨none,[(0,4),(1,2)]⟩)
def strategy84 : Checked layout palette where
  moves := moves84
  allowed := mask84
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves85 : Plan (Fin 6) := (.one ⟨none,[(0,1),(3,4)]⟩)
def strategy85 : Checked layout palette where
  moves := moves85
  allowed := mask85
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves86 : Plan (Fin 6) := (.one ⟨some (4,5),[(0,2)]⟩)
def strategy86 : Checked layout palette where
  moves := moves86
  allowed := mask86
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves87 : Plan (Fin 6) := (.one ⟨some (1,0),[(2,5)]⟩)
def strategy87 : Checked layout palette where
  moves := moves87
  allowed := mask87
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves88 : Plan (Fin 6) := (.one ⟨none,[(0,3),(1,4),(2,5)]⟩)
def strategy88 : Checked layout palette where
  moves := moves88
  allowed := mask88
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves89 : Plan (Fin 6) := (.one ⟨none,[(2,3),(4,5)]⟩)
def strategy89 : Checked layout palette where
  moves := moves89
  allowed := mask89
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves90 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (5,4),[]⟩),(.dead 0),(.dead 1)])
def strategy90 : Checked layout palette where
  moves := moves90
  allowed := mask90
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves91 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 1),(.one ⟨none,[(2,5)]⟩)])
def strategy91 : Checked layout palette where
  moves := moves91
  allowed := mask91
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves92 : Plan (Fin 6) := (.one ⟨some (4,5),[(1,3)]⟩)
def strategy92 : Checked layout palette where
  moves := moves92
  allowed := mask92
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves93 : Plan (Fin 6) := (.one ⟨some (0,2),[(1,5)]⟩)
def strategy93 : Checked layout palette where
  moves := moves93
  allowed := mask93
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves94 : Plan (Fin 6) := (.one ⟨some (5,4),[(1,3)]⟩)
def strategy94 : Checked layout palette where
  moves := moves94
  allowed := mask94
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves95 : Plan (Fin 6) := (.one ⟨some (4,3),[(1,2)]⟩)
def strategy95 : Checked layout palette where
  moves := moves95
  allowed := mask95
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
