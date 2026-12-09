module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_2

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves368 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,3),[]⟩),(.dead 1),(.one ⟨none,[]⟩)])
def strategy368 : Checked layout palette where
  moves := moves368
  allowed := mask368
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves369 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,2),[]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy369 : Checked layout palette where
  moves := moves369
  allowed := mask369
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves370 : Plan (Fin 6) := (.two (0,1) (5,3) ![(.one ⟨none,[(0,4),(2,3)]⟩),(.dead 1),(.one ⟨none,[]⟩)])
def strategy370 : Checked layout palette where
  moves := moves370
  allowed := mask370
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves371 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,5),[]⟩),(.dead 1),(.one ⟨some (2,1),[]⟩)])
def strategy371 : Checked layout palette where
  moves := moves371
  allowed := mask371
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves372 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨some (0,1),[(3,5)]⟩),(.one ⟨none,[(3,4)]⟩),(.one ⟨some (2,1),[]⟩)])
def strategy372 : Checked layout palette where
  moves := moves372
  allowed := mask372
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves373 : Plan (Fin 6) := (.two (2,1) (4,5) ![(.one ⟨some (2,1),[]⟩),(.dead 9),(.one ⟨some (0,1),[]⟩)])
def strategy373 : Checked layout palette where
  moves := moves373
  allowed := mask373
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves374 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨none,[(2,5)]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy374 : Checked layout palette where
  moves := moves374
  allowed := mask374
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves375 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨some (4,3),[]⟩),(.one ⟨none,[(0,3)]⟩),(.one ⟨none,[(3,4)]⟩)])
def strategy375 : Checked layout palette where
  moves := moves375
  allowed := mask375
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves376 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (3,4),[]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy376 : Checked layout palette where
  moves := moves376
  allowed := mask376
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves377 : Plan (Fin 6) := (.two (2,0) (3,4) ![(.one ⟨none,[(0,5),(1,3)]⟩),(.one ⟨none,[]⟩),(.dead 0)])
def strategy377 : Checked layout palette where
  moves := moves377
  allowed := mask377
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves378 : Plan (Fin 6) := (.two (0,1) (5,3) ![(.one ⟨some (1,0),[]⟩),(.dead 1),(.one ⟨some (1,0),[]⟩)])
def strategy378 : Checked layout palette where
  moves := moves378
  allowed := mask378
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves379 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (3,5),[]⟩),(.dead 1),(.one ⟨none,[(2,5)]⟩)])
def strategy379 : Checked layout palette where
  moves := moves379
  allowed := mask379
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves380 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨none,[(2,3)]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy380 : Checked layout palette where
  moves := moves380
  allowed := mask380
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves381 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (5,3),[]⟩),(.dead 0),(.one ⟨none,[(2,5)]⟩)])
def strategy381 : Checked layout palette where
  moves := moves381
  allowed := mask381
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves382 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.one ⟨some (0,2),[]⟩),(.dead 1),(.dead 0)])
def strategy382 : Checked layout palette where
  moves := moves382
  allowed := mask382
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves383 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (4,3),[(1,5)]⟩),(.dead 0),(.one ⟨some (4,3),[]⟩)])
def strategy383 : Checked layout palette where
  moves := moves383
  allowed := mask383
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
