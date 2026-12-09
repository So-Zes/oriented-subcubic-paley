module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_1

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves160 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨none,[(1,4)]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy160 : Checked layout palette where
  moves := moves160
  allowed := mask160
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves161 : Plan (Fin 6) := (.one ⟨some (5,4),[(0,3)]⟩)
def strategy161 : Checked layout palette where
  moves := moves161
  allowed := mask161
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves162 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.two (0,1) (5,3) ![(.dead 1),(.dead 3),(.one ⟨none,[(2,4)]⟩)]),(.dead 0),(.dead 1)])
def strategy162 : Checked layout palette where
  moves := moves162
  allowed := mask162
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves163 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (2,1),[(0,5)]⟩),(.dead 1),(.one ⟨none,[(2,5)]⟩)])
def strategy163 : Checked layout palette where
  moves := moves163
  allowed := mask163
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves164 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨some (2,0),[]⟩),(.one ⟨none,[(0,3)]⟩),(.one ⟨some (0,1),[]⟩)])
def strategy164 : Checked layout palette where
  moves := moves164
  allowed := mask164
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves165 : Plan (Fin 6) := (.one ⟨some (4,3),[(0,5)]⟩)
def strategy165 : Checked layout palette where
  moves := moves165
  allowed := mask165
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves166 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.two (0,1) (4,5) ![(.one ⟨none,[(2,3)]⟩),(.dead 2),(.dead 0)]),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy166 : Checked layout palette where
  moves := moves166
  allowed := mask166
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves167 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[(1,4)]⟩),(.dead 1)])
def strategy167 : Checked layout palette where
  moves := moves167
  allowed := mask167
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves168 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (0,1),[(2,4)]⟩),(.dead 0),(.dead 1)])
def strategy168 : Checked layout palette where
  moves := moves168
  allowed := mask168
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves169 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (2,1),[]⟩),(.one ⟨some (0,2),[]⟩),(.dead 1)])
def strategy169 : Checked layout palette where
  moves := moves169
  allowed := mask169
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves170 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (2,1),[]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy170 : Checked layout palette where
  moves := moves170
  allowed := mask170
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves171 : Plan (Fin 6) := (.one ⟨some (4,5),[(2,3)]⟩)
def strategy171 : Checked layout palette where
  moves := moves171
  allowed := mask171
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves172 : Plan (Fin 6) := (.one ⟨some (4,3),[(2,5)]⟩)
def strategy172 : Checked layout palette where
  moves := moves172
  allowed := mask172
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves173 : Plan (Fin 6) := (.one ⟨none,[(1,4),(2,5)]⟩)
def strategy173 : Checked layout palette where
  moves := moves173
  allowed := mask173
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves174 : Plan (Fin 6) := (.one ⟨some (5,3),[(0,1)]⟩)
def strategy174 : Checked layout palette where
  moves := moves174
  allowed := mask174
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves175 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨none,[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy175 : Checked layout palette where
  moves := moves175
  allowed := mask175
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
