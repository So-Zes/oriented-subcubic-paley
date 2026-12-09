module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves0 : Plan (Fin 6) := (.one ⟨some (2,1),[]⟩)
def strategy0 : Checked layout palette where
  moves := moves0
  allowed := mask0
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves1 : Plan (Fin 6) := (.one ⟨some (1,0),[]⟩)
def strategy1 : Checked layout palette where
  moves := moves1
  allowed := mask1
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves2 : Plan (Fin 6) := (.one ⟨none,[(0,1)]⟩)
def strategy2 : Checked layout palette where
  moves := moves2
  allowed := mask2
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves3 : Plan (Fin 6) := (.one ⟨some (3,4),[]⟩)
def strategy3 : Checked layout palette where
  moves := moves3
  allowed := mask3
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves4 : Plan (Fin 6) := (.one ⟨some (0,2),[]⟩)
def strategy4 : Checked layout palette where
  moves := moves4
  allowed := mask4
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves5 : Plan (Fin 6) := (.one ⟨none,[(1,2),(3,5)]⟩)
def strategy5 : Checked layout palette where
  moves := moves5
  allowed := mask5
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves6 : Plan (Fin 6) := (.one ⟨none,[(0,2)]⟩)
def strategy6 : Checked layout palette where
  moves := moves6
  allowed := mask6
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves7 : Plan (Fin 6) := (.one ⟨some (0,2),[(1,4)]⟩)
def strategy7 : Checked layout palette where
  moves := moves7
  allowed := mask7
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves8 : Plan (Fin 6) := (.one ⟨some (5,4),[(0,2)]⟩)
def strategy8 : Checked layout palette where
  moves := moves8
  allowed := mask8
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves9 : Plan (Fin 6) := (.one ⟨none,[(2,4)]⟩)
def strategy9 : Checked layout palette where
  moves := moves9
  allowed := mask9
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves10 : Plan (Fin 6) := (.one ⟨none,[(0,2),(1,3)]⟩)
def strategy10 : Checked layout palette where
  moves := moves10
  allowed := mask10
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves11 : Plan (Fin 6) := (.one ⟨some (5,3),[]⟩)
def strategy11 : Checked layout palette where
  moves := moves11
  allowed := mask11
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves12 : Plan (Fin 6) := (.one ⟨none,[(0,1),(2,3)]⟩)
def strategy12 : Checked layout palette where
  moves := moves12
  allowed := mask12
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves13 : Plan (Fin 6) := (.one ⟨some (2,1),[(0,4)]⟩)
def strategy13 : Checked layout palette where
  moves := moves13
  allowed := mask13
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves14 : Plan (Fin 6) := (.one ⟨none,[(3,5)]⟩)
def strategy14 : Checked layout palette where
  moves := moves14
  allowed := mask14
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves15 : Plan (Fin 6) := (.one ⟨some (4,5),[]⟩)
def strategy15 : Checked layout palette where
  moves := moves15
  allowed := mask15
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
