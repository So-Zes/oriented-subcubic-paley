module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_2

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves256 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.one ⟨some (1,0),[]⟩),(.dead 1),(.dead 0)])
def strategy256 : Checked layout palette where
  moves := moves256
  allowed := mask256
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves257 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.two (1,0) (4,5) ![(.one ⟨some (1,2),[]⟩),(.dead 6),(.one ⟨some (4,3),[]⟩)]),(.dead 1),(.dead 0)])
def strategy257 : Checked layout palette where
  moves := moves257
  allowed := mask257
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves258 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy258 : Checked layout palette where
  moves := moves258
  allowed := mask258
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves259 : Plan (Fin 6) := (.two (1,0) (4,5) ![(.two (1,0) (4,3) ![(.one ⟨some (1,0),[]⟩),(.dead 6),(.dead 0)]),(.one ⟨some (1,0),[]⟩),(.one ⟨some (1,0),[]⟩)])
def strategy259 : Checked layout palette where
  moves := moves259
  allowed := mask259
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves260 : Plan (Fin 6) := (.one ⟨some (1,0),[(4,5)]⟩)
def strategy260 : Checked layout palette where
  moves := moves260
  allowed := mask260
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves261 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.two (1,0) (4,5) ![(.one ⟨some (4,3),[]⟩),(.dead 6),(.one ⟨some (0,1),[]⟩)]),(.dead 1),(.dead 0)])
def strategy261 : Checked layout palette where
  moves := moves261
  allowed := mask261
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves262 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.two (1,0) (4,3) ![(.dead 1),(.dead 4),(.dead 0)]),(.one ⟨some (2,0),[]⟩),(.dead 1)])
def strategy262 : Checked layout palette where
  moves := moves262
  allowed := mask262
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves263 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.two (1,0) (3,5) ![(.one ⟨some (5,4),[]⟩),(.dead 6),(.dead 1)]),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy263 : Checked layout palette where
  moves := moves263
  allowed := mask263
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves264 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.two (1,0) (3,5) ![(.two (1,0) (5,4) ![(.one ⟨some (1,2),[]⟩),(.dead 0),(.dead 8)]),(.dead 6),(.dead 1)]),(.one ⟨some (3,4),[]⟩),(.dead 1)])
def strategy264 : Checked layout palette where
  moves := moves264
  allowed := mask264
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves265 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (2,0),[]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy265 : Checked layout palette where
  moves := moves265
  allowed := mask265
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves266 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (3,4),[]⟩),(.one ⟨some (1,2),[]⟩),(.dead 1)])
def strategy266 : Checked layout palette where
  moves := moves266
  allowed := mask266
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves267 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.one ⟨some (1,2),[]⟩),(.dead 1),(.dead 0)])
def strategy267 : Checked layout palette where
  moves := moves267
  allowed := mask267
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves268 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,0),[(2,4)]⟩),(.one ⟨some (1,0),[]⟩),(.dead 1)])
def strategy268 : Checked layout palette where
  moves := moves268
  allowed := mask268
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves269 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[(1,5),(3,4)]⟩),(.dead 1)])
def strategy269 : Checked layout palette where
  moves := moves269
  allowed := mask269
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves270 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (3,5),[]⟩),(.one ⟨some (0,1),[]⟩),(.dead 1)])
def strategy270 : Checked layout palette where
  moves := moves270
  allowed := mask270
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves271 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.two (1,0) (4,3) ![(.dead 1),(.dead 4),(.dead 0)]),(.one ⟨some (3,5),[]⟩),(.dead 1)])
def strategy271 : Checked layout palette where
  moves := moves271
  allowed := mask271
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
