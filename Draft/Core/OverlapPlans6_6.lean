module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves96 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨some (0,1),[]⟩),(.dead 1)])
def strategy96 : Checked layout palette where
  moves := moves96
  allowed := mask96
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves97 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨none,[(3,4)]⟩),(.dead 0),(.dead 1)])
def strategy97 : Checked layout palette where
  moves := moves97
  allowed := mask97
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves98 : Plan (Fin 6) := (.one ⟨some (0,1),[(2,5)]⟩)
def strategy98 : Checked layout palette where
  moves := moves98
  allowed := mask98
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves99 : Plan (Fin 6) := (.one ⟨some (3,5),[(0,4)]⟩)
def strategy99 : Checked layout palette where
  moves := moves99
  allowed := mask99
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves100 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (2,1),[]⟩),(.dead 0),(.dead 1)])
def strategy100 : Checked layout palette where
  moves := moves100
  allowed := mask100
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves101 : Plan (Fin 6) := (.one ⟨some (4,3),[(1,5)]⟩)
def strategy101 : Checked layout palette where
  moves := moves101
  allowed := mask101
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves102 : Plan (Fin 6) := (.one ⟨some (5,3),[(0,2)]⟩)
def strategy102 : Checked layout palette where
  moves := moves102
  allowed := mask102
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves103 : Plan (Fin 6) := (.one ⟨some (3,5),[(0,2)]⟩)
def strategy103 : Checked layout palette where
  moves := moves103
  allowed := mask103
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves104 : Plan (Fin 6) := (.one ⟨some (1,0),[(3,5)]⟩)
def strategy104 : Checked layout palette where
  moves := moves104
  allowed := mask104
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves105 : Plan (Fin 6) := (.one ⟨some (1,0),[(2,4)]⟩)
def strategy105 : Checked layout palette where
  moves := moves105
  allowed := mask105
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves106 : Plan (Fin 6) := (.one ⟨none,[(1,3),(4,5)]⟩)
def strategy106 : Checked layout palette where
  moves := moves106
  allowed := mask106
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves107 : Plan (Fin 6) := (.one ⟨none,[(0,4),(1,5)]⟩)
def strategy107 : Checked layout palette where
  moves := moves107
  allowed := mask107
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves108 : Plan (Fin 6) := (.one ⟨none,[(0,2),(1,3),(4,5)]⟩)
def strategy108 : Checked layout palette where
  moves := moves108
  allowed := mask108
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves109 : Plan (Fin 6) := (.one ⟨some (1,0),[(3,4)]⟩)
def strategy109 : Checked layout palette where
  moves := moves109
  allowed := mask109
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves110 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (3,4),[]⟩),(.one ⟨some (0,2),[]⟩),(.dead 1)])
def strategy110 : Checked layout palette where
  moves := moves110
  allowed := mask110
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves111 : Plan (Fin 6) := (.one ⟨some (5,3),[(2,4)]⟩)
def strategy111 : Checked layout palette where
  moves := moves111
  allowed := mask111
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
