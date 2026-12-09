module

public import Draft.Core.OverlapLayout5
public import Draft.Core.OverlapMasks5_0

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots5
open NamedQuery

def moves16 : Plan (Fin 5) := (.one ⟨none,[(0,2),(1,3)]⟩)
def strategy16 : Checked layout palette where
  moves := moves16
  allowed := mask16
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves17 : Plan (Fin 5) := (.one ⟨some (1,4),[]⟩)
def strategy17 : Checked layout palette where
  moves := moves17
  allowed := mask17
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves18 : Plan (Fin 5) := (.one ⟨none,[(0,1),(2,4)]⟩)
def strategy18 : Checked layout palette where
  moves := moves18
  allowed := mask18
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves19 : Plan (Fin 5) := (.one ⟨none,[(1,4)]⟩)
def strategy19 : Checked layout palette where
  moves := moves19
  allowed := mask19
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves20 : Plan (Fin 5) := (.one ⟨none,[(0,4)]⟩)
def strategy20 : Checked layout palette where
  moves := moves20
  allowed := mask20
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves21 : Plan (Fin 5) := (.one ⟨some (0,1),[]⟩)
def strategy21 : Checked layout palette where
  moves := moves21
  allowed := mask21
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves22 : Plan (Fin 5) := (.one ⟨none,[(0,3),(1,4)]⟩)
def strategy22 : Checked layout palette where
  moves := moves22
  allowed := mask22
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves23 : Plan (Fin 5) := (.one ⟨some (4,3),[]⟩)
def strategy23 : Checked layout palette where
  moves := moves23
  allowed := mask23
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves24 : Plan (Fin 5) := (.one ⟨some (1,2),[]⟩)
def strategy24 : Checked layout palette where
  moves := moves24
  allowed := mask24
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves25 : Plan (Fin 5) := (.one ⟨some (2,0),[]⟩)
def strategy25 : Checked layout palette where
  moves := moves25
  allowed := mask25
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves26 : Plan (Fin 5) := (.one ⟨none,[(1,2),(3,4)]⟩)
def strategy26 : Checked layout palette where
  moves := moves26
  allowed := mask26
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves27 : Plan (Fin 5) := (.one ⟨none,[(0,2),(3,4)]⟩)
def strategy27 : Checked layout palette where
  moves := moves27
  allowed := mask27
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves28 : Plan (Fin 5) := (.one ⟨none,[(0,4),(2,3)]⟩)
def strategy28 : Checked layout palette where
  moves := moves28
  allowed := mask28
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves29 : Plan (Fin 5) := (.one ⟨none,[(0,1),(2,3)]⟩)
def strategy29 : Checked layout palette where
  moves := moves29
  allowed := mask29
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves30 : Plan (Fin 5) := (.one ⟨none,[(0,4),(1,2)]⟩)
def strategy30 : Checked layout palette where
  moves := moves30
  allowed := mask30
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves31 : Plan (Fin 5) := (.one ⟨none,[(0,3),(1,2)]⟩)
def strategy31 : Checked layout palette where
  moves := moves31
  allowed := mask31
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots5
