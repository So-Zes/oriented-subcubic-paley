module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_1

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves240 : Plan (Fin 6) := (.two (1,0) (5,3) ![(.one ⟨some (5,4),[]⟩),(.dead 1),(.one ⟨none,[(2,5)]⟩)])
def strategy240 : Checked layout palette where
  moves := moves240
  allowed := mask240
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves241 : Plan (Fin 6) := (.two (0,2) (5,3) ![(.one ⟨none,[(0,4)]⟩),(.one ⟨none,[]⟩),(.one ⟨none,[(0,4),(3,5)]⟩)])
def strategy241 : Checked layout palette where
  moves := moves241
  allowed := mask241
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves242 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy242 : Checked layout palette where
  moves := moves242
  allowed := mask242
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves243 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨none,[(2,4)]⟩),(.one ⟨none,[]⟩),(.one ⟨none,[(2,4)]⟩)])
def strategy243 : Checked layout palette where
  moves := moves243
  allowed := mask243
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves244 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.one ⟨none,[]⟩),(.dead 1),(.dead 0)])
def strategy244 : Checked layout palette where
  moves := moves244
  allowed := mask244
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves245 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨none,[(3,5)]⟩),(.dead 0),(.one ⟨none,[(3,5)]⟩)])
def strategy245 : Checked layout palette where
  moves := moves245
  allowed := mask245
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves246 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨none,[(1,4),(2,3)]⟩),(.one ⟨none,[(1,4)]⟩),(.dead 7)])
def strategy246 : Checked layout palette where
  moves := moves246
  allowed := mask246
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves247 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (0,2),[(3,5)]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy247 : Checked layout palette where
  moves := moves247
  allowed := mask247
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves248 : Plan (Fin 6) := (.two (1,0) (5,4) ![(.two (0,1) (3,4) ![(.one ⟨none,[]⟩),(.dead 2),(.dead 10)]),(.one ⟨none,[(0,3)]⟩),(.one ⟨none,[(2,5)]⟩)])
def strategy248 : Checked layout palette where
  moves := moves248
  allowed := mask248
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves249 : Plan (Fin 6) := (.one ⟨some (4,5),[(1,2)]⟩)
def strategy249 : Checked layout palette where
  moves := moves249
  allowed := mask249
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves250 : Plan (Fin 6) := (.one ⟨some (4,3),[(0,2),(1,5)]⟩)
def strategy250 : Checked layout palette where
  moves := moves250
  allowed := mask250
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves251 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (3,4),[]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy251 : Checked layout palette where
  moves := moves251
  allowed := mask251
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves252 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (5,4),[]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy252 : Checked layout palette where
  moves := moves252
  allowed := mask252
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves253 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.two (1,0) (5,3) ![(.dead 1),(.dead 4),(.one ⟨some (1,0),[]⟩)]),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy253 : Checked layout palette where
  moves := moves253
  allowed := mask253
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves254 : Plan (Fin 6) := (.two (1,0) (4,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨some (1,0),[]⟩),(.one ⟨none,[]⟩)])
def strategy254 : Checked layout palette where
  moves := moves254
  allowed := mask254
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves255 : Plan (Fin 6) := (.two (1,0) (5,4) ![(.one ⟨some (5,4),[(2,3)]⟩),(.one ⟨none,[(2,3)]⟩),(.one ⟨some (1,0),[]⟩)])
def strategy255 : Checked layout palette where
  moves := moves255
  allowed := mask255
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
