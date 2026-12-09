module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_2

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves336 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[(0,4)]⟩),(.dead 1)])
def strategy336 : Checked layout palette where
  moves := moves336
  allowed := mask336
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves337 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.dead 2),(.dead 1)]),(.dead 0),(.dead 1)])
def strategy337 : Checked layout palette where
  moves := moves337
  allowed := mask337
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves338 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,3),[]⟩),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy338 : Checked layout palette where
  moves := moves338
  allowed := mask338
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves339 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (2,1),[]⟩),(.dead 1),(.one ⟨some (2,1),[]⟩)])
def strategy339 : Checked layout palette where
  moves := moves339
  allowed := mask339
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves340 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨none,[(1,2)]⟩),(.one ⟨none,[(0,2)]⟩),(.one ⟨some (0,2),[(1,4)]⟩)])
def strategy340 : Checked layout palette where
  moves := moves340
  allowed := mask340
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves341 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (3,5),[(0,2)]⟩),(.dead 1),(.one ⟨none,[]⟩)])
def strategy341 : Checked layout palette where
  moves := moves341
  allowed := mask341
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves342 : Plan (Fin 6) := (.one ⟨some (0,2),[(3,4)]⟩)
def strategy342 : Checked layout palette where
  moves := moves342
  allowed := mask342
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves343 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (5,3),[]⟩),(.dead 0),(.dead 1)])
def strategy343 : Checked layout palette where
  moves := moves343
  allowed := mask343
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves344 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[(2,5)]⟩),(.dead 1),(.one ⟨none,[]⟩)])
def strategy344 : Checked layout palette where
  moves := moves344
  allowed := mask344
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves345 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[(2,3)]⟩),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy345 : Checked layout palette where
  moves := moves345
  allowed := mask345
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves346 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,2),[]⟩),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy346 : Checked layout palette where
  moves := moves346
  allowed := mask346
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves347 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 1),(.one ⟨none,[]⟩)])
def strategy347 : Checked layout palette where
  moves := moves347
  allowed := mask347
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves348 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.two (0,1) (4,5) ![(.one ⟨some (2,1),[]⟩),(.dead 2),(.dead 0)]),(.dead 1),(.one ⟨some (4,3),[]⟩)])
def strategy348 : Checked layout palette where
  moves := moves348
  allowed := mask348
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves349 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨none,[(1,5),(2,4)]⟩),(.dead 0),(.dead 1)])
def strategy349 : Checked layout palette where
  moves := moves349
  allowed := mask349
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves350 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨none,[(2,5),(3,4)]⟩),(.dead 0),(.dead 1)])
def strategy350 : Checked layout palette where
  moves := moves350
  allowed := mask350
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves351 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (4,3),[]⟩),(.one ⟨some (0,1),[]⟩),(.dead 1)])
def strategy351 : Checked layout palette where
  moves := moves351
  allowed := mask351
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
