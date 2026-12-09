module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_1

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves144 : Plan (Fin 6) := (.one ⟨some (2,1),[(4,5)]⟩)
def strategy144 : Checked layout palette where
  moves := moves144
  allowed := mask144
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves145 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 1),(.one ⟨some (2,0),[]⟩)])
def strategy145 : Checked layout palette where
  moves := moves145
  allowed := mask145
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves146 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.two (0,1) (5,3) ![(.dead 1),(.dead 3),(.one ⟨some (0,1),[]⟩)]),(.dead 0),(.dead 1)])
def strategy146 : Checked layout palette where
  moves := moves146
  allowed := mask146
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves147 : Plan (Fin 6) := (.one ⟨none,[(0,4),(2,5)]⟩)
def strategy147 : Checked layout palette where
  moves := moves147
  allowed := mask147
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves148 : Plan (Fin 6) := (.one ⟨some (5,3),[(0,4)]⟩)
def strategy148 : Checked layout palette where
  moves := moves148
  allowed := mask148
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves149 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨none,[(0,2)]⟩),(.one ⟨none,[]⟩),(.one ⟨none,[]⟩)])
def strategy149 : Checked layout palette where
  moves := moves149
  allowed := mask149
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves150 : Plan (Fin 6) := (.two (1,2) (4,3) ![(.one ⟨some (4,3),[]⟩),(.one ⟨none,[]⟩),(.one ⟨some (4,3),[]⟩)])
def strategy150 : Checked layout palette where
  moves := moves150
  allowed := mask150
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves151 : Plan (Fin 6) := (.one ⟨none,[(0,1),(2,4)]⟩)
def strategy151 : Checked layout palette where
  moves := moves151
  allowed := mask151
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves152 : Plan (Fin 6) := (.one ⟨none,[(0,3),(1,5)]⟩)
def strategy152 : Checked layout palette where
  moves := moves152
  allowed := mask152
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves153 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.two (0,1) (5,3) ![(.dead 1),(.dead 3),(.one ⟨some (2,0),[]⟩)]),(.dead 0),(.dead 1)])
def strategy153 : Checked layout palette where
  moves := moves153
  allowed := mask153
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves154 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (2,0),[]⟩),(.dead 1),(.one ⟨none,[(2,5)]⟩)])
def strategy154 : Checked layout palette where
  moves := moves154
  allowed := mask154
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves155 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (2,0),[]⟩),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy155 : Checked layout palette where
  moves := moves155
  allowed := mask155
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves156 : Plan (Fin 6) := (.one ⟨some (2,1),[(0,4),(3,5)]⟩)
def strategy156 : Checked layout palette where
  moves := moves156
  allowed := mask156
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves157 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy157 : Checked layout palette where
  moves := moves157
  allowed := mask157
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves158 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[(3,5)]⟩),(.dead 1)])
def strategy158 : Checked layout palette where
  moves := moves158
  allowed := mask158
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves159 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨none,[(1,4),(2,5)]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy159 : Checked layout palette where
  moves := moves159
  allowed := mask159
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
