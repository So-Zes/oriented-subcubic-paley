module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves112 : Plan (Fin 6) := (.one ⟨none,[(0,5),(2,3)]⟩)
def strategy112 : Checked layout palette where
  moves := moves112
  allowed := mask112
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves113 : Plan (Fin 6) := (.one ⟨none,[(2,5),(3,4)]⟩)
def strategy113 : Checked layout palette where
  moves := moves113
  allowed := mask113
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves114 : Plan (Fin 6) := (.one ⟨some (0,2),[(3,5)]⟩)
def strategy114 : Checked layout palette where
  moves := moves114
  allowed := mask114
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves115 : Plan (Fin 6) := (.one ⟨none,[(1,5),(2,4)]⟩)
def strategy115 : Checked layout palette where
  moves := moves115
  allowed := mask115
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves116 : Plan (Fin 6) := (.one ⟨some (1,2),[(0,3)]⟩)
def strategy116 : Checked layout palette where
  moves := moves116
  allowed := mask116
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves117 : Plan (Fin 6) := (.one ⟨none,[(0,1),(2,3),(4,5)]⟩)
def strategy117 : Checked layout palette where
  moves := moves117
  allowed := mask117
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves118 : Plan (Fin 6) := (.one ⟨none,[(1,2),(3,4)]⟩)
def strategy118 : Checked layout palette where
  moves := moves118
  allowed := mask118
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves119 : Plan (Fin 6) := (.one ⟨none,[(0,3),(1,4)]⟩)
def strategy119 : Checked layout palette where
  moves := moves119
  allowed := mask119
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves120 : Plan (Fin 6) := (.one ⟨some (2,1),[(3,5)]⟩)
def strategy120 : Checked layout palette where
  moves := moves120
  allowed := mask120
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves121 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (3,4),[]⟩),(.dead 0),(.dead 1)])
def strategy121 : Checked layout palette where
  moves := moves121
  allowed := mask121
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves122 : Plan (Fin 6) := (.one ⟨some (2,0),[(3,5)]⟩)
def strategy122 : Checked layout palette where
  moves := moves122
  allowed := mask122
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves123 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy123 : Checked layout palette where
  moves := moves123
  allowed := mask123
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves124 : Plan (Fin 6) := (.two (0,1) (5,4) ![(.two (0,1) (5,3) ![(.dead 0),(.dead 2),(.one ⟨some (2,0),[]⟩)]),(.one ⟨some (0,1),[]⟩),(.one ⟨some (2,0),[]⟩)])
def strategy124 : Checked layout palette where
  moves := moves124
  allowed := mask124
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves125 : Plan (Fin 6) := (.one ⟨some (2,0),[(1,3)]⟩)
def strategy125 : Checked layout palette where
  moves := moves125
  allowed := mask125
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves126 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.two (0,1) (5,3) ![(.dead 1),(.dead 3),(.one ⟨some (5,4),[]⟩)]),(.dead 0),(.dead 1)])
def strategy126 : Checked layout palette where
  moves := moves126
  allowed := mask126
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves127 : Plan (Fin 6) := (.one ⟨some (2,0),[(3,4)]⟩)
def strategy127 : Checked layout palette where
  moves := moves127
  allowed := mask127
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
