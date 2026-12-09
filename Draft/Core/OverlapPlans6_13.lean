module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_1

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves208 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[(0,5)]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy208 : Checked layout palette where
  moves := moves208
  allowed := mask208
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves209 : Plan (Fin 6) := (.two (1,0) (5,4) ![(.one ⟨some (1,0),[]⟩),(.one ⟨some (1,0),[]⟩),(.one ⟨none,[]⟩)])
def strategy209 : Checked layout palette where
  moves := moves209
  allowed := mask209
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves210 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,0),[]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy210 : Checked layout palette where
  moves := moves210
  allowed := mask210
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves211 : Plan (Fin 6) := (.two (1,2) (5,4) ![(.one ⟨some (0,2),[]⟩),(.one ⟨some (0,2),[]⟩),(.dead 9)])
def strategy211 : Checked layout palette where
  moves := moves211
  allowed := mask211
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves212 : Plan (Fin 6) := (.one ⟨some (1,2),[(3,4)]⟩)
def strategy212 : Checked layout palette where
  moves := moves212
  allowed := mask212
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves213 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.one ⟨some (3,5),[]⟩),(.dead 1),(.dead 0)])
def strategy213 : Checked layout palette where
  moves := moves213
  allowed := mask213
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves214 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨none,[(0,5)]⟩)])
def strategy214 : Checked layout palette where
  moves := moves214
  allowed := mask214
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves215 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy215 : Checked layout palette where
  moves := moves215
  allowed := mask215
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves216 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨some (5,3),[]⟩),(.one ⟨some (3,4),[]⟩),(.dead 7)])
def strategy216 : Checked layout palette where
  moves := moves216
  allowed := mask216
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves217 : Plan (Fin 6) := (.two (1,0) (4,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[]⟩),(.one ⟨some (1,0),[]⟩)])
def strategy217 : Checked layout palette where
  moves := moves217
  allowed := mask217
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves218 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(0,5)]⟩),(.dead 1)])
def strategy218 : Checked layout palette where
  moves := moves218
  allowed := mask218
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves219 : Plan (Fin 6) := (.two (0,2) (4,5) ![(.one ⟨none,[]⟩),(.one ⟨none,[]⟩),(.dead 7)])
def strategy219 : Checked layout palette where
  moves := moves219
  allowed := mask219
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves220 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨none,[(1,5)]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy220 : Checked layout palette where
  moves := moves220
  allowed := mask220
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves221 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (1,2),[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy221 : Checked layout palette where
  moves := moves221
  allowed := mask221
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves222 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (4,3),[]⟩),(.dead 0),(.one ⟨some (0,1),[]⟩)])
def strategy222 : Checked layout palette where
  moves := moves222
  allowed := mask222
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves223 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,0),[(2,3)]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy223 : Checked layout palette where
  moves := moves223
  allowed := mask223
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
