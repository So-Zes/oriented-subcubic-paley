module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_1

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves176 : Plan (Fin 6) := (.one ⟨none,[(0,4),(2,3)]⟩)
def strategy176 : Checked layout palette where
  moves := moves176
  allowed := mask176
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves177 : Plan (Fin 6) := (.one ⟨some (1,2),[(3,5)]⟩)
def strategy177 : Checked layout palette where
  moves := moves177
  allowed := mask177
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves178 : Plan (Fin 6) := (.two (1,2) (4,3) ![(.one ⟨some (4,3),[]⟩),(.one ⟨some (4,3),[]⟩),(.one ⟨none,[]⟩)])
def strategy178 : Checked layout palette where
  moves := moves178
  allowed := mask178
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves179 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨some (4,5),[]⟩),(.one ⟨none,[(1,3)]⟩),(.one ⟨some (0,1),[]⟩)])
def strategy179 : Checked layout palette where
  moves := moves179
  allowed := mask179
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves180 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (0,1),[(2,3)]⟩),(.dead 0),(.dead 1)])
def strategy180 : Checked layout palette where
  moves := moves180
  allowed := mask180
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves181 : Plan (Fin 6) := (.one ⟨some (1,2),[(0,4)]⟩)
def strategy181 : Checked layout palette where
  moves := moves181
  allowed := mask181
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves182 : Plan (Fin 6) := (.one ⟨some (5,4),[(2,3)]⟩)
def strategy182 : Checked layout palette where
  moves := moves182
  allowed := mask182
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves183 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (3,5),[]⟩),(.dead 1),(.one ⟨some (3,5),[]⟩)])
def strategy183 : Checked layout palette where
  moves := moves183
  allowed := mask183
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves184 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (1,2),[]⟩),(.dead 0),(.dead 1)])
def strategy184 : Checked layout palette where
  moves := moves184
  allowed := mask184
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves185 : Plan (Fin 6) := (.one ⟨none,[(1,5),(3,4)]⟩)
def strategy185 : Checked layout palette where
  moves := moves185
  allowed := mask185
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves186 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (1,2),[]⟩),(.dead 1),(.one ⟨none,[(2,4)]⟩)])
def strategy186 : Checked layout palette where
  moves := moves186
  allowed := mask186
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves187 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 1),(.one ⟨none,[(2,3)]⟩)])
def strategy187 : Checked layout palette where
  moves := moves187
  allowed := mask187
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves188 : Plan (Fin 6) := (.one ⟨some (0,2),[(4,5)]⟩)
def strategy188 : Checked layout palette where
  moves := moves188
  allowed := mask188
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves189 : Plan (Fin 6) := (.one ⟨some (0,2),[(1,3)]⟩)
def strategy189 : Checked layout palette where
  moves := moves189
  allowed := mask189
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves190 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (4,5),[]⟩),(.dead 1),(.one ⟨none,[(0,1)]⟩)])
def strategy190 : Checked layout palette where
  moves := moves190
  allowed := mask190
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves191 : Plan (Fin 6) := (.two (0,2) (3,5) ![(.one ⟨none,[(0,1)]⟩),(.one ⟨some (0,2),[(1,4)]⟩),(.one ⟨none,[(0,2)]⟩)])
def strategy191 : Checked layout palette where
  moves := moves191
  allowed := mask191
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
