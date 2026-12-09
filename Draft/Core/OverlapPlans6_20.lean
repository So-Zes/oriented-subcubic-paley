module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_2

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves320 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 1),(.one ⟨none,[(0,1),(3,4)]⟩)])
def strategy320 : Checked layout palette where
  moves := moves320
  allowed := mask320
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves321 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (4,3),[]⟩),(.one ⟨some (0,2),[]⟩),(.dead 1)])
def strategy321 : Checked layout palette where
  moves := moves321
  allowed := mask321
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves322 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.two (0,1) (4,5) ![(.one ⟨some (4,5),[]⟩),(.dead 2),(.dead 0)]),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy322 : Checked layout palette where
  moves := moves322
  allowed := mask322
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves323 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.two (0,1) (4,5) ![(.one ⟨some (0,1),[]⟩),(.dead 2),(.dead 0)]),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy323 : Checked layout palette where
  moves := moves323
  allowed := mask323
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves324 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (3,5),[]⟩),(.one ⟨some (2,1),[]⟩),(.dead 1)])
def strategy324 : Checked layout palette where
  moves := moves324
  allowed := mask324
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves325 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,2),[]⟩),(.one ⟨some (0,1),[]⟩),(.dead 1)])
def strategy325 : Checked layout palette where
  moves := moves325
  allowed := mask325
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves326 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨none,[(0,2),(1,5)]⟩),(.dead 0),(.dead 1)])
def strategy326 : Checked layout palette where
  moves := moves326
  allowed := mask326
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves327 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (3,4),[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy327 : Checked layout palette where
  moves := moves327
  allowed := mask327
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves328 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨none,[(2,5)]⟩)])
def strategy328 : Checked layout palette where
  moves := moves328
  allowed := mask328
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves329 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (5,3),[]⟩),(.dead 0),(.one ⟨some (4,3),[]⟩)])
def strategy329 : Checked layout palette where
  moves := moves329
  allowed := mask329
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves330 : Plan (Fin 6) := (.one ⟨some (2,1),[(3,4)]⟩)
def strategy330 : Checked layout palette where
  moves := moves330
  allowed := mask330
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves331 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨none,[(1,3)]⟩)])
def strategy331 : Checked layout palette where
  moves := moves331
  allowed := mask331
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves332 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨some (2,1),[]⟩),(.one ⟨none,[]⟩),(.one ⟨none,[(1,5)]⟩)])
def strategy332 : Checked layout palette where
  moves := moves332
  allowed := mask332
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves333 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (4,5),[]⟩),(.one ⟨some (0,1),[]⟩),(.dead 1)])
def strategy333 : Checked layout palette where
  moves := moves333
  allowed := mask333
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves334 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,5),[]⟩),(.dead 1),(.one ⟨some (0,2),[]⟩)])
def strategy334 : Checked layout palette where
  moves := moves334
  allowed := mask334
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves335 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,5),[]⟩),(.dead 1),(.one ⟨none,[(2,5),(3,4)]⟩)])
def strategy335 : Checked layout palette where
  moves := moves335
  allowed := mask335
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
