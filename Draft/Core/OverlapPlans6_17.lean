module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_2

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves272 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,2),[(0,4)]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy272 : Checked layout palette where
  moves := moves272
  allowed := mask272
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves273 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (3,5),[]⟩),(.one ⟨some (3,5),[]⟩),(.dead 1)])
def strategy273 : Checked layout palette where
  moves := moves273
  allowed := mask273
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves274 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (0,2),[]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy274 : Checked layout palette where
  moves := moves274
  allowed := mask274
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves275 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.two (1,0) (4,3) ![(.dead 1),(.dead 4),(.dead 0)]),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy275 : Checked layout palette where
  moves := moves275
  allowed := mask275
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves276 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (5,3),[]⟩),(.one ⟨some (3,4),[]⟩),(.dead 1)])
def strategy276 : Checked layout palette where
  moves := moves276
  allowed := mask276
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves277 : Plan (Fin 6) := (.one ⟨some (1,0),[(2,4),(3,5)]⟩)
def strategy277 : Checked layout palette where
  moves := moves277
  allowed := mask277
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves278 : Plan (Fin 6) := (.two (1,0) (4,5) ![(.one ⟨some (4,5),[]⟩),(.one ⟨some (1,0),[]⟩),(.one ⟨some (4,3),[]⟩)])
def strategy278 : Checked layout palette where
  moves := moves278
  allowed := mask278
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves279 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (2,0),[]⟩),(.one ⟨none,[(3,4)]⟩),(.dead 1)])
def strategy279 : Checked layout palette where
  moves := moves279
  allowed := mask279
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves280 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy280 : Checked layout palette where
  moves := moves280
  allowed := mask280
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves281 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[]⟩),(.one ⟨some (1,2),[]⟩),(.dead 1)])
def strategy281 : Checked layout palette where
  moves := moves281
  allowed := mask281
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves282 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,2),[]⟩),(.one ⟨some (1,2),[]⟩),(.dead 1)])
def strategy282 : Checked layout palette where
  moves := moves282
  allowed := mask282
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves283 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[(3,5)]⟩),(.dead 1)])
def strategy283 : Checked layout palette where
  moves := moves283
  allowed := mask283
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves284 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (0,1),[(2,5)]⟩),(.dead 0),(.dead 1)])
def strategy284 : Checked layout palette where
  moves := moves284
  allowed := mask284
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves285 : Plan (Fin 6) := (.one ⟨none,[(0,4),(1,3)]⟩)
def strategy285 : Checked layout palette where
  moves := moves285
  allowed := mask285
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves286 : Plan (Fin 6) := (.two (0,1) (5,4) ![(.one ⟨none,[]⟩),(.one ⟨none,[]⟩),(.one ⟨none,[(0,1)]⟩)])
def strategy286 : Checked layout palette where
  moves := moves286
  allowed := mask286
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves287 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨none,[]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy287 : Checked layout palette where
  moves := moves287
  allowed := mask287
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
