module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_3

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves416 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.one ⟨none,[(1,5)]⟩)])
def strategy416 : Checked layout palette where
  moves := moves416
  allowed := mask416
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves417 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (2,1),[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy417 : Checked layout palette where
  moves := moves417
  allowed := mask417
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves418 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨none,[(1,3)]⟩),(.one ⟨none,[]⟩),(.dead 7)])
def strategy418 : Checked layout palette where
  moves := moves418
  allowed := mask418
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves419 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (2,1),[]⟩),(.one ⟨none,[(1,4)]⟩),(.one ⟨none,[]⟩)])
def strategy419 : Checked layout palette where
  moves := moves419
  allowed := mask419
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves420 : Plan (Fin 6) := (.two (0,2) (4,5) ![(.one ⟨some (0,2),[]⟩),(.one ⟨none,[]⟩),(.dead 7)])
def strategy420 : Checked layout palette where
  moves := moves420
  allowed := mask420
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves421 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(1,3)]⟩),(.one ⟨none,[]⟩)])
def strategy421 : Checked layout palette where
  moves := moves421
  allowed := mask421
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves422 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (3,4),[]⟩),(.dead 0),(.one ⟨none,[(4,5)]⟩)])
def strategy422 : Checked layout palette where
  moves := moves422
  allowed := mask422
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves423 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨none,[(1,4),(2,5)]⟩),(.dead 0),(.one ⟨none,[(2,5)]⟩)])
def strategy423 : Checked layout palette where
  moves := moves423
  allowed := mask423
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves424 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (4,5),[(1,3)]⟩),(.dead 0),(.one ⟨some (4,3),[]⟩)])
def strategy424 : Checked layout palette where
  moves := moves424
  allowed := mask424
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves425 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy425 : Checked layout palette where
  moves := moves425
  allowed := mask425
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves426 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (1,2),[]⟩),(.one ⟨some (1,2),[]⟩),(.one ⟨some (0,2),[]⟩)])
def strategy426 : Checked layout palette where
  moves := moves426
  allowed := mask426
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves427 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.two (0,2) (4,3) ![(.one ⟨none,[(1,5)]⟩),(.dead 12),(.one ⟨none,[(1,5)]⟩)]),(.one ⟨some (0,2),[]⟩),(.one ⟨some (1,2),[]⟩)])
def strategy427 : Checked layout palette where
  moves := moves427
  allowed := mask427
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves428 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (0,2),[]⟩),(.one ⟨some (0,2),[]⟩),(.one ⟨none,[(0,4)]⟩)])
def strategy428 : Checked layout palette where
  moves := moves428
  allowed := mask428
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves429 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (3,4),[]⟩),(.dead 0),(.one ⟨none,[(1,2)]⟩)])
def strategy429 : Checked layout palette where
  moves := moves429
  allowed := mask429
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves430 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨none,[(1,4)]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy430 : Checked layout palette where
  moves := moves430
  allowed := mask430
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves431 : Plan (Fin 6) := (.two (0,2) (4,5) ![(.one ⟨none,[(1,3)]⟩),(.one ⟨none,[]⟩),(.dead 7)])
def strategy431 : Checked layout palette where
  moves := moves431
  allowed := mask431
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
