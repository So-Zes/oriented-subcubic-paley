module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_1

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves128 : Plan (Fin 6) := (.one ⟨some (0,1),[(2,3)]⟩)
def strategy128 : Checked layout palette where
  moves := moves128
  allowed := mask128
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves129 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.two (0,1) (4,5) ![(.two (0,1) (3,5) ![(.dead 1),(.one ⟨some (1,2),[]⟩),(.dead 4)]),(.dead 2),(.dead 0)]),(.dead 1),(.two (0,1) (4,5) ![(.two (2,0) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 2),(.dead 2)]),(.dead 5),(.dead 6)])])
def strategy129 : Checked layout palette where
  moves := moves129
  allowed := mask129
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves130 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[(2,5)]⟩),(.one ⟨none,[(1,2)]⟩)])
def strategy130 : Checked layout palette where
  moves := moves130
  allowed := mask130
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves131 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.two (0,1) (4,5) ![(.one ⟨some (2,0),[]⟩),(.dead 2),(.dead 0)]),(.dead 1),(.one ⟨some (2,0),[]⟩)])
def strategy131 : Checked layout palette where
  moves := moves131
  allowed := mask131
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves132 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.two (0,1) (4,5) ![(.one ⟨some (2,0),[]⟩),(.dead 2),(.dead 0)]),(.dead 1),(.one ⟨some (0,1),[]⟩)])
def strategy132 : Checked layout palette where
  moves := moves132
  allowed := mask132
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves133 : Plan (Fin 6) := (.one ⟨some (2,0),[(1,5)]⟩)
def strategy133 : Checked layout palette where
  moves := moves133
  allowed := mask133
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves134 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (3,4),[(2,5)]⟩),(.dead 0),(.dead 1)])
def strategy134 : Checked layout palette where
  moves := moves134
  allowed := mask134
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves135 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨none,[(2,4),(3,5)]⟩),(.dead 0),(.dead 1)])
def strategy135 : Checked layout palette where
  moves := moves135
  allowed := mask135
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves136 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy136 : Checked layout palette where
  moves := moves136
  allowed := mask136
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves137 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (2,0),[]⟩),(.dead 0),(.dead 1)])
def strategy137 : Checked layout palette where
  moves := moves137
  allowed := mask137
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves138 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (2,0),[]⟩),(.one ⟨none,[(2,5)]⟩),(.dead 1)])
def strategy138 : Checked layout palette where
  moves := moves138
  allowed := mask138
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves139 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,3),[(2,5)]⟩),(.dead 1),(.one ⟨some (4,5),[]⟩)])
def strategy139 : Checked layout palette where
  moves := moves139
  allowed := mask139
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves140 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,5),[]⟩),(.dead 1),(.one ⟨some (2,0),[]⟩)])
def strategy140 : Checked layout palette where
  moves := moves140
  allowed := mask140
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves141 : Plan (Fin 6) := (.two (0,1) (5,4) ![(.one ⟨some (2,0),[]⟩),(.one ⟨none,[]⟩),(.one ⟨some (0,1),[]⟩)])
def strategy141 : Checked layout palette where
  moves := moves141
  allowed := mask141
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves142 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[(1,2)]⟩),(.dead 1)])
def strategy142 : Checked layout palette where
  moves := moves142
  allowed := mask142
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves143 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (0,1),[]⟩),(.one ⟨none,[(2,4)]⟩),(.dead 1)])
def strategy143 : Checked layout palette where
  moves := moves143
  allowed := mask143
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
