module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_2

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves288 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy288 : Checked layout palette where
  moves := moves288
  allowed := mask288
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves289 : Plan (Fin 6) := (.two (1,0) (4,5) ![(.one ⟨some (5,3),[]⟩),(.one ⟨some (1,2),[]⟩),(.one ⟨some (4,3),[]⟩)])
def strategy289 : Checked layout palette where
  moves := moves289
  allowed := mask289
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves290 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.two (1,0) (3,5) ![(.one ⟨some (1,0),[]⟩),(.dead 6),(.dead 1)]),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy290 : Checked layout palette where
  moves := moves290
  allowed := mask290
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves291 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (2,0),[]⟩),(.one ⟨some (2,0),[]⟩),(.dead 1)])
def strategy291 : Checked layout palette where
  moves := moves291
  allowed := mask291
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves292 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.two (1,0) (5,3) ![(.dead 1),(.dead 4),(.one ⟨none,[(2,3)]⟩)]),(.one ⟨some (3,4),[]⟩),(.dead 1)])
def strategy292 : Checked layout palette where
  moves := moves292
  allowed := mask292
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves293 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.two (1,0) (5,3) ![(.dead 1),(.dead 4),(.one ⟨none,[(3,5)]⟩)]),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy293 : Checked layout palette where
  moves := moves293
  allowed := mask293
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves294 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.two (1,0) (5,3) ![(.one ⟨some (1,0),[(2,5)]⟩),(.dead 1),(.dead 2)]),(.dead 1),(.dead 0)])
def strategy294 : Checked layout palette where
  moves := moves294
  allowed := mask294
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves295 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.two (1,0) (3,4) ![(.one ⟨some (1,0),[]⟩),(.dead 6),(.dead 1)]),(.one ⟨some (1,2),[]⟩),(.dead 1)])
def strategy295 : Checked layout palette where
  moves := moves295
  allowed := mask295
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves296 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[(0,1),(2,5)]⟩),(.dead 1)])
def strategy296 : Checked layout palette where
  moves := moves296
  allowed := mask296
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves297 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(1,4)]⟩),(.dead 1)])
def strategy297 : Checked layout palette where
  moves := moves297
  allowed := mask297
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves298 : Plan (Fin 6) := (.one ⟨some (0,1),[(4,5)]⟩)
def strategy298 : Checked layout palette where
  moves := moves298
  allowed := mask298
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves299 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨none,[(0,2)]⟩),(.one ⟨none,[(0,2)]⟩),(.dead 1)])
def strategy299 : Checked layout palette where
  moves := moves299
  allowed := mask299
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves300 : Plan (Fin 6) := (.two (0,2) (4,5) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[(0,3),(1,2)]⟩),(.dead 7)])
def strategy300 : Checked layout palette where
  moves := moves300
  allowed := mask300
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves301 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨none,[(0,5)]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy301 : Checked layout palette where
  moves := moves301
  allowed := mask301
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves302 : Plan (Fin 6) := (.one ⟨none,[(0,2),(1,5),(3,4)]⟩)
def strategy302 : Checked layout palette where
  moves := moves302
  allowed := mask302
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves303 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨none,[(1,4)]⟩)])
def strategy303 : Checked layout palette where
  moves := moves303
  allowed := mask303
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
