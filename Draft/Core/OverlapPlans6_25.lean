module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_3

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves400 : Plan (Fin 6) := (.two (0,2) (5,3) ![(.one ⟨some (0,2),[]⟩),(.one ⟨none,[(1,3)]⟩),(.one ⟨some (0,2),[]⟩)])
def strategy400 : Checked layout palette where
  moves := moves400
  allowed := mask400
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves401 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.one ⟨none,[(0,2)]⟩)])
def strategy401 : Checked layout palette where
  moves := moves401
  allowed := mask401
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves402 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,2),[]⟩),(.dead 0),(.one ⟨none,[(2,5)]⟩)])
def strategy402 : Checked layout palette where
  moves := moves402
  allowed := mask402
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves403 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.two (0,2) (4,5) ![(.one ⟨some (0,2),[]⟩),(.dead 2),(.dead 0)]),(.dead 0),(.one ⟨some (0,2),[]⟩)])
def strategy403 : Checked layout palette where
  moves := moves403
  allowed := mask403
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves404 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.one ⟨none,[(0,2)]⟩)])
def strategy404 : Checked layout palette where
  moves := moves404
  allowed := mask404
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves405 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (1,2),[]⟩),(.dead 0),(.one ⟨some (1,2),[]⟩)])
def strategy405 : Checked layout palette where
  moves := moves405
  allowed := mask405
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves406 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,2),[]⟩),(.dead 0),(.one ⟨none,[(1,5)]⟩)])
def strategy406 : Checked layout palette where
  moves := moves406
  allowed := mask406
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves407 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (3,4),[]⟩),(.dead 0),(.one ⟨some (3,4),[]⟩)])
def strategy407 : Checked layout palette where
  moves := moves407
  allowed := mask407
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves408 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,2),[]⟩),(.dead 0),(.one ⟨some (0,2),[]⟩)])
def strategy408 : Checked layout palette where
  moves := moves408
  allowed := mask408
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves409 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.one ⟨none,[(2,5)]⟩)])
def strategy409 : Checked layout palette where
  moves := moves409
  allowed := mask409
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves410 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨none,[(1,3),(2,4)]⟩),(.one ⟨none,[(1,3)]⟩),(.one ⟨none,[(2,4)]⟩)])
def strategy410 : Checked layout palette where
  moves := moves410
  allowed := mask410
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves411 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.two (0,2) (4,3) ![(.one ⟨some (1,0),[]⟩),(.dead 12),(.one ⟨some (1,0),[]⟩)]),(.one ⟨some (1,0),[]⟩),(.one ⟨some (1,2),[]⟩)])
def strategy411 : Checked layout palette where
  moves := moves411
  allowed := mask411
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves412 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[]⟩),(.one ⟨none,[(1,4)]⟩)])
def strategy412 : Checked layout palette where
  moves := moves412
  allowed := mask412
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves413 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (4,5),[]⟩),(.one ⟨some (1,2),[]⟩),(.one ⟨some (0,2),[]⟩)])
def strategy413 : Checked layout palette where
  moves := moves413
  allowed := mask413
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves414 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[(1,5)]⟩),(.one ⟨some (0,2),[]⟩)])
def strategy414 : Checked layout palette where
  moves := moves414
  allowed := mask414
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves415 : Plan (Fin 6) := (.two (0,2) (5,3) ![(.one ⟨some (3,4),[]⟩),(.one ⟨none,[(0,4)]⟩),(.one ⟨some (1,2),[]⟩)])
def strategy415 : Checked layout palette where
  moves := moves415
  allowed := mask415
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
