module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_3

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves384 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (2,1),[]⟩),(.dead 0),(.one ⟨none,[(1,4)]⟩)])
def strategy384 : Checked layout palette where
  moves := moves384
  allowed := mask384
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves385 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (1,2),[]⟩),(.dead 1),(.one ⟨none,[(0,1),(2,4)]⟩)])
def strategy385 : Checked layout palette where
  moves := moves385
  allowed := mask385
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves386 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (3,4),[]⟩),(.dead 0),(.one ⟨some (0,2),[]⟩)])
def strategy386 : Checked layout palette where
  moves := moves386
  allowed := mask386
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves387 : Plan (Fin 6) := (.two (0,2) (5,3) ![(.one ⟨some (1,2),[(0,4)]⟩),(.one ⟨none,[(0,4),(1,3)]⟩),(.one ⟨none,[(1,4)]⟩)])
def strategy387 : Checked layout palette where
  moves := moves387
  allowed := mask387
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves388 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.one ⟨some (0,2),[]⟩)])
def strategy388 : Checked layout palette where
  moves := moves388
  allowed := mask388
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves389 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy389 : Checked layout palette where
  moves := moves389
  allowed := mask389
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves390 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (0,2),[]⟩),(.one ⟨some (0,2),[]⟩),(.dead 1)])
def strategy390 : Checked layout palette where
  moves := moves390
  allowed := mask390
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves391 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨some (1,0),[]⟩)])
def strategy391 : Checked layout palette where
  moves := moves391
  allowed := mask391
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves392 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.one ⟨some (0,2),[]⟩)])
def strategy392 : Checked layout palette where
  moves := moves392
  allowed := mask392
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves393 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨none,[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy393 : Checked layout palette where
  moves := moves393
  allowed := mask393
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves394 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (4,3),[]⟩),(.dead 0),(.one ⟨some (2,0),[]⟩)])
def strategy394 : Checked layout palette where
  moves := moves394
  allowed := mask394
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves395 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨some (3,4),[]⟩),(.one ⟨some (1,0),[]⟩),(.dead 7)])
def strategy395 : Checked layout palette where
  moves := moves395
  allowed := mask395
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves396 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨none,[(0,4),(1,5)]⟩),(.one ⟨none,[(1,5)]⟩),(.one ⟨none,[(0,4)]⟩)])
def strategy396 : Checked layout palette where
  moves := moves396
  allowed := mask396
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves397 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (0,2),[]⟩),(.one ⟨none,[]⟩),(.one ⟨none,[(0,4)]⟩)])
def strategy397 : Checked layout palette where
  moves := moves397
  allowed := mask397
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves398 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (4,5),[]⟩),(.one ⟨some (3,5),[]⟩),(.one ⟨some (0,2),[]⟩)])
def strategy398 : Checked layout palette where
  moves := moves398
  allowed := mask398
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves399 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨none,[(1,5)]⟩)])
def strategy399 : Checked layout palette where
  moves := moves399
  allowed := mask399
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
