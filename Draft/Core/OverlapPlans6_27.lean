module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_3

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves432 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (4,3),[]⟩),(.dead 0),(.one ⟨some (1,0),[]⟩)])
def strategy432 : Checked layout palette where
  moves := moves432
  allowed := mask432
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves433 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (3,5),[]⟩),(.dead 0),(.one ⟨some (0,2),[]⟩)])
def strategy433 : Checked layout palette where
  moves := moves433
  allowed := mask433
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves434 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(2,4)]⟩)])
def strategy434 : Checked layout palette where
  moves := moves434
  allowed := mask434
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves435 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(1,3)]⟩),(.one ⟨some (0,2),[]⟩)])
def strategy435 : Checked layout palette where
  moves := moves435
  allowed := mask435
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves436 : Plan (Fin 6) := (.one ⟨some (3,5),[(0,1)]⟩)
def strategy436 : Checked layout palette where
  moves := moves436
  allowed := mask436
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves437 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨none,[(1,4)]⟩),(.one ⟨none,[(1,4)]⟩),(.dead 7)])
def strategy437 : Checked layout palette where
  moves := moves437
  allowed := mask437
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves438 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy438 : Checked layout palette where
  moves := moves438
  allowed := mask438
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves439 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[(0,1),(3,4)]⟩),(.dead 1)])
def strategy439 : Checked layout palette where
  moves := moves439
  allowed := mask439
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves440 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(0,1)]⟩),(.dead 1)])
def strategy440 : Checked layout palette where
  moves := moves440
  allowed := mask440
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves441 : Plan (Fin 6) := (.one ⟨some (5,4),[(1,2)]⟩)
def strategy441 : Checked layout palette where
  moves := moves441
  allowed := mask441
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves442 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 1),(.one ⟨none,[(1,2)]⟩)])
def strategy442 : Checked layout palette where
  moves := moves442
  allowed := mask442
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves443 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨some (5,3),[]⟩),(.one ⟨some (0,1),[]⟩),(.dead 7)])
def strategy443 : Checked layout palette where
  moves := moves443
  allowed := mask443
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves444 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.two (0,2) (4,5) ![(.one ⟨some (4,3),[]⟩),(.dead 2),(.dead 0)]),(.dead 0),(.one ⟨some (4,3),[]⟩)])
def strategy444 : Checked layout palette where
  moves := moves444
  allowed := mask444
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves445 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (4,3),[]⟩),(.one ⟨none,[(2,3)]⟩),(.dead 1)])
def strategy445 : Checked layout palette where
  moves := moves445
  allowed := mask445
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves446 : Plan (Fin 6) := (.two (0,2) (4,5) ![(.one ⟨some (5,3),[]⟩),(.one ⟨none,[(0,3)]⟩),(.dead 7)])
def strategy446 : Checked layout palette where
  moves := moves446
  allowed := mask446
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves447 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (3,4),[(0,5)]⟩),(.one ⟨some (1,2),[]⟩),(.dead 1)])
def strategy447 : Checked layout palette where
  moves := moves447
  allowed := mask447
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
