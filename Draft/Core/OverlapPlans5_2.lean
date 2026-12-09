module

public import Draft.Core.OverlapLayout5
public import Draft.Core.OverlapMasks5_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots5
open NamedQuery

def moves32 : Plan (Fin 5) := (.one ⟨none,[(0,2),(1,4)]⟩)
def strategy32 : Checked layout palette where
  moves := moves32
  allowed := mask32
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves33 : Plan (Fin 5) := (.one ⟨none,[(0,4),(1,3)]⟩)
def strategy33 : Checked layout palette where
  moves := moves33
  allowed := mask33
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves34 : Plan (Fin 5) := (.one ⟨some (3,4),[]⟩)
def strategy34 : Checked layout palette where
  moves := moves34
  allowed := mask34
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves35 : Plan (Fin 5) := (.one ⟨some (0,1),[(3,4)]⟩)
def strategy35 : Checked layout palette where
  moves := moves35
  allowed := mask35
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves36 : Plan (Fin 5) := (.one ⟨none,[(1,3),(2,4)]⟩)
def strategy36 : Checked layout palette where
  moves := moves36
  allowed := mask36
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves37 : Plan (Fin 5) := (.one ⟨some (0,1),[(2,4)]⟩)
def strategy37 : Checked layout palette where
  moves := moves37
  allowed := mask37
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves38 : Plan (Fin 5) := (.one ⟨some (4,1),[]⟩)
def strategy38 : Checked layout palette where
  moves := moves38
  allowed := mask38
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves39 : Plan (Fin 5) := (.one ⟨some (2,1),[(0,4)]⟩)
def strategy39 : Checked layout palette where
  moves := moves39
  allowed := mask39
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves40 : Plan (Fin 5) := (.one ⟨none,[(1,4),(2,3)]⟩)
def strategy40 : Checked layout palette where
  moves := moves40
  allowed := mask40
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves41 : Plan (Fin 5) := (.one ⟨some (1,4),[(2,3)]⟩)
def strategy41 : Checked layout palette where
  moves := moves41
  allowed := mask41
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves42 : Plan (Fin 5) := (.one ⟨some (3,1),[(0,2)]⟩)
def strategy42 : Checked layout palette where
  moves := moves42
  allowed := mask42
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves43 : Plan (Fin 5) := (.one ⟨some (1,3),[(0,2)]⟩)
def strategy43 : Checked layout palette where
  moves := moves43
  allowed := mask43
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves44 : Plan (Fin 5) := (.one ⟨some (3,1),[(0,4)]⟩)
def strategy44 : Checked layout palette where
  moves := moves44
  allowed := mask44
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves45 : Plan (Fin 5) := (.one ⟨some (1,0),[(2,3)]⟩)
def strategy45 : Checked layout palette where
  moves := moves45
  allowed := mask45
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves46 : Plan (Fin 5) := (.one ⟨some (1,3),[(2,4)]⟩)
def strategy46 : Checked layout palette where
  moves := moves46
  allowed := mask46
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves47 : Plan (Fin 5) := (.one ⟨some (1,0),[(3,4)]⟩)
def strategy47 : Checked layout palette where
  moves := moves47
  allowed := mask47
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots5
