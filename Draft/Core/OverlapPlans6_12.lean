module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_1

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves192 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨some (5,4),[]⟩),(.one ⟨some (5,4),[]⟩),(.dead 7)])
def strategy192 : Checked layout palette where
  moves := moves192
  allowed := mask192
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves193 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy193 : Checked layout palette where
  moves := moves193
  allowed := mask193
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves194 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.two (1,0) (5,3) ![(.dead 1),(.dead 4),(.one ⟨some (1,2),[]⟩)]),(.two (1,0) (5,3) ![(.one ⟨some (1,2),[]⟩),(.dead 6),(.dead 2)]),(.dead 1)])
def strategy194 : Checked layout palette where
  moves := moves194
  allowed := mask194
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves195 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[(0,5)]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy195 : Checked layout palette where
  moves := moves195
  allowed := mask195
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves196 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(1,5)]⟩),(.dead 1)])
def strategy196 : Checked layout palette where
  moves := moves196
  allowed := mask196
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves197 : Plan (Fin 6) := (.two (1,0) (3,4) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[(3,4)]⟩),(.dead 1)])
def strategy197 : Checked layout palette where
  moves := moves197
  allowed := mask197
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves198 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨none,[(0,5),(1,3)]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy198 : Checked layout palette where
  moves := moves198
  allowed := mask198
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves199 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.one ⟨none,[(1,5)]⟩),(.dead 1),(.dead 0)])
def strategy199 : Checked layout palette where
  moves := moves199
  allowed := mask199
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves200 : Plan (Fin 6) := (.one ⟨some (1,2),[(4,5)]⟩)
def strategy200 : Checked layout palette where
  moves := moves200
  allowed := mask200
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves201 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.two (1,0) (4,5) ![(.two (1,0) (5,3) ![(.one ⟨some (1,2),[]⟩),(.dead 1),(.dead 8)]),(.dead 6),(.one ⟨some (0,1),[]⟩)]),(.dead 1),(.dead 0)])
def strategy201 : Checked layout palette where
  moves := moves201
  allowed := mask201
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves202 : Plan (Fin 6) := (.two (1,0) (4,3) ![(.one ⟨some (4,3),[]⟩),(.dead 1),(.dead 0)])
def strategy202 : Checked layout palette where
  moves := moves202
  allowed := mask202
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves203 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,2),[]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy203 : Checked layout palette where
  moves := moves203
  allowed := mask203
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves204 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,0),[]⟩),(.dead 0),(.one ⟨some (0,2),[]⟩)])
def strategy204 : Checked layout palette where
  moves := moves204
  allowed := mask204
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves205 : Plan (Fin 6) := (.two (1,0) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[(0,4)]⟩),(.dead 1)])
def strategy205 : Checked layout palette where
  moves := moves205
  allowed := mask205
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves206 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (1,2),[]⟩),(.dead 0),(.one ⟨some (1,0),[]⟩)])
def strategy206 : Checked layout palette where
  moves := moves206
  allowed := mask206
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves207 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (3,4),[]⟩),(.dead 0),(.one ⟨none,[(2,5)]⟩)])
def strategy207 : Checked layout palette where
  moves := moves207
  allowed := mask207
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
