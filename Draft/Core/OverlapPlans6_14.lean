module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_1

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves224 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨none,[(3,5)]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy224 : Checked layout palette where
  moves := moves224
  allowed := mask224
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves225 : Plan (Fin 6) := (.one ⟨some (1,0),[(2,3)]⟩)
def strategy225 : Checked layout palette where
  moves := moves225
  allowed := mask225
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves226 : Plan (Fin 6) := (.one ⟨some (3,5),[(2,4)]⟩)
def strategy226 : Checked layout palette where
  moves := moves226
  allowed := mask226
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves227 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (0,2),[]⟩),(.one ⟨none,[(2,4)]⟩),(.dead 1)])
def strategy227 : Checked layout palette where
  moves := moves227
  allowed := mask227
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves228 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨none,[(1,3)]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy228 : Checked layout palette where
  moves := moves228
  allowed := mask228
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves229 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨some (0,2),[]⟩),(.dead 1)])
def strategy229 : Checked layout palette where
  moves := moves229
  allowed := mask229
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves230 : Plan (Fin 6) := (.one ⟨some (3,4),[(1,2)]⟩)
def strategy230 : Checked layout palette where
  moves := moves230
  allowed := mask230
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves231 : Plan (Fin 6) := (.one ⟨none,[(0,4),(1,2),(3,5)]⟩)
def strategy231 : Checked layout palette where
  moves := moves231
  allowed := mask231
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves232 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.one ⟨none,[(2,4)]⟩),(.dead 1),(.dead 0)])
def strategy232 : Checked layout palette where
  moves := moves232
  allowed := mask232
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves233 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨none,[(2,4)]⟩),(.dead 1),(.one ⟨none,[]⟩)])
def strategy233 : Checked layout palette where
  moves := moves233
  allowed := mask233
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves234 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨none,[(1,5)]⟩),(.one ⟨none,[(1,5)]⟩),(.one ⟨none,[]⟩)])
def strategy234 : Checked layout palette where
  moves := moves234
  allowed := mask234
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves235 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,0),[(2,5)]⟩),(.one ⟨some (1,2),[]⟩),(.dead 1)])
def strategy235 : Checked layout palette where
  moves := moves235
  allowed := mask235
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves236 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨some (1,0),[]⟩)])
def strategy236 : Checked layout palette where
  moves := moves236
  allowed := mask236
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves237 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨none,[(2,5)]⟩),(.dead 0),(.one ⟨none,[(2,5)]⟩)])
def strategy237 : Checked layout palette where
  moves := moves237
  allowed := mask237
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves238 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨some (3,5),[]⟩),(.one ⟨none,[(1,4)]⟩),(.dead 7)])
def strategy238 : Checked layout palette where
  moves := moves238
  allowed := mask238
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves239 : Plan (Fin 6) := (.one ⟨some (3,5),[(1,4)]⟩)
def strategy239 : Checked layout palette where
  moves := moves239
  allowed := mask239
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
