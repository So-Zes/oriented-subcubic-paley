module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_2

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves352 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[(2,3)]⟩),(.dead 1)])
def strategy352 : Checked layout palette where
  moves := moves352
  allowed := mask352
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves353 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,5),[(2,3)]⟩),(.dead 1),(.one ⟨some (0,2),[]⟩)])
def strategy353 : Checked layout palette where
  moves := moves353
  allowed := mask353
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves354 : Plan (Fin 6) := (.two (0,1) (5,3) ![(.one ⟨none,[(0,4)]⟩),(.dead 1),(.one ⟨none,[]⟩)])
def strategy354 : Checked layout palette where
  moves := moves354
  allowed := mask354
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves355 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,3),[]⟩),(.dead 1),(.one ⟨none,[(2,4)]⟩)])
def strategy355 : Checked layout palette where
  moves := moves355
  allowed := mask355
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves356 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨none,[(0,1),(2,5)]⟩),(.dead 0),(.dead 1)])
def strategy356 : Checked layout palette where
  moves := moves356
  allowed := mask356
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves357 : Plan (Fin 6) := (.two (0,1) (5,4) ![(.one ⟨some (3,5),[]⟩),(.one ⟨none,[(2,4)]⟩),(.one ⟨some (0,2),[]⟩)])
def strategy357 : Checked layout palette where
  moves := moves357
  allowed := mask357
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves358 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (0,1),[]⟩),(.dead 0),(.one ⟨none,[(2,5)]⟩)])
def strategy358 : Checked layout palette where
  moves := moves358
  allowed := mask358
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves359 : Plan (Fin 6) := (.one ⟨some (5,4),[(0,2),(1,3)]⟩)
def strategy359 : Checked layout palette where
  moves := moves359
  allowed := mask359
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves360 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨some (4,5),[]⟩),(.one ⟨some (4,5),[]⟩),(.one ⟨none,[]⟩)])
def strategy360 : Checked layout palette where
  moves := moves360
  allowed := mask360
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves361 : Plan (Fin 6) := (.one ⟨some (3,4),[(0,1)]⟩)
def strategy361 : Checked layout palette where
  moves := moves361
  allowed := mask361
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves362 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨none,[(0,2)]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy362 : Checked layout palette where
  moves := moves362
  allowed := mask362
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves363 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (3,4),[(1,5)]⟩),(.dead 0),(.dead 1)])
def strategy363 : Checked layout palette where
  moves := moves363
  allowed := mask363
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves364 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,3),[]⟩),(.dead 1),(.one ⟨some (0,2),[]⟩)])
def strategy364 : Checked layout palette where
  moves := moves364
  allowed := mask364
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves365 : Plan (Fin 6) := (.two (2,1) (4,3) ![(.two (0,1) (3,4) ![(.one ⟨none,[]⟩),(.dead 10),(.dead 11)]),(.one ⟨none,[(2,5)]⟩),(.one ⟨none,[(0,3)]⟩)])
def strategy365 : Checked layout palette where
  moves := moves365
  allowed := mask365
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves366 : Plan (Fin 6) := (.two (0,1) (5,3) ![(.one ⟨some (4,3),[]⟩),(.dead 1),(.one ⟨some (2,1),[]⟩)])
def strategy366 : Checked layout palette where
  moves := moves366
  allowed := mask366
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves367 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (3,4),[(0,5)]⟩),(.dead 0),(.dead 1)])
def strategy367 : Checked layout palette where
  moves := moves367
  allowed := mask367
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
