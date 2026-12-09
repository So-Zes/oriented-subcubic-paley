module

public import Draft.Core.OverlapLayout6
public import Draft.Core.OverlapMasks6_2

@[expose] public section

/-! Certified patch strategies and their boundary spectra. -/

namespace Seven.PentagonUnion.Overlap.Slots6
open NamedQuery

def moves304 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.two (0,2) (4,5) ![(.one ⟨some (4,5),[]⟩),(.dead 2),(.dead 0)]),(.dead 0),(.one ⟨some (5,3),[]⟩)])
def strategy304 : Checked layout palette where
  moves := moves304
  allowed := mask304
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves305 : Plan (Fin 6) := (.two (0,2) (3,4) ![(.one ⟨some (3,4),[]⟩),(.dead 0),(.one ⟨some (2,1),[]⟩)])
def strategy305 : Checked layout palette where
  moves := moves305
  allowed := mask305
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves306 : Plan (Fin 6) := (.two (0,2) (5,4) ![(.one ⟨some (0,2),[]⟩),(.one ⟨none,[(1,3)]⟩),(.dead 7)])
def strategy306 : Checked layout palette where
  moves := moves306
  allowed := mask306
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves307 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨none,[(1,4)]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy307 : Checked layout palette where
  moves := moves307
  allowed := mask307
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves308 : Plan (Fin 6) := (.two (0,1) (3,4) ![(.one ⟨some (0,2),[]⟩),(.dead 0),(.dead 1)])
def strategy308 : Checked layout palette where
  moves := moves308
  allowed := mask308
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves309 : Plan (Fin 6) := (.two (0,2) (4,3) ![(.one ⟨some (4,5),[]⟩),(.dead 0),(.one ⟨none,[]⟩)])
def strategy309 : Checked layout palette where
  moves := moves309
  allowed := mask309
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves310 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,2),[]⟩),(.dead 1),(.one ⟨some (0,2),[]⟩)])
def strategy310 : Checked layout palette where
  moves := moves310
  allowed := mask310
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves311 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.two (0,1) (4,5) ![(.one ⟨some (4,3),[]⟩),(.dead 2),(.dead 0)]),(.dead 1),(.one ⟨some (4,3),[]⟩)])
def strategy311 : Checked layout palette where
  moves := moves311
  allowed := mask311
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves312 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨some (0,1),[]⟩),(.dead 1),(.one ⟨none,[(0,1)]⟩)])
def strategy312 : Checked layout palette where
  moves := moves312
  allowed := mask312
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves313 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨some (2,1),[]⟩),(.one ⟨some (0,2),[]⟩),(.one ⟨none,[]⟩)])
def strategy313 : Checked layout palette where
  moves := moves313
  allowed := mask313
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves314 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (1,0),[]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy314 : Checked layout palette where
  moves := moves314
  allowed := mask314
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves315 : Plan (Fin 6) := (.two (0,1) (4,5) ![(.one ⟨some (4,3),[]⟩),(.one ⟨none,[(0,1)]⟩),(.one ⟨none,[]⟩)])
def strategy315 : Checked layout palette where
  moves := moves315
  allowed := mask315
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves316 : Plan (Fin 6) := (.two (0,1) (4,3) ![(.one ⟨none,[(1,5),(2,3)]⟩),(.dead 1),(.one ⟨none,[(1,5)]⟩)])
def strategy316 : Checked layout palette where
  moves := moves316
  allowed := mask316
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves317 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (3,4),[]⟩),(.one ⟨none,[(0,4)]⟩),(.dead 1)])
def strategy317 : Checked layout palette where
  moves := moves317
  allowed := mask317
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves318 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (4,3),[]⟩),(.one ⟨none,[]⟩),(.dead 1)])
def strategy318 : Checked layout palette where
  moves := moves318
  allowed := mask318
  playable := by decide +kernel
  spectrum := by decide +kernel

def moves319 : Plan (Fin 6) := (.two (0,1) (3,5) ![(.one ⟨some (4,5),[]⟩),(.one ⟨some (3,5),[]⟩),(.dead 1)])
def strategy319 : Checked layout palette where
  moves := moves319
  allowed := mask319
  playable := by decide +kernel
  spectrum := by decide +kernel

end Seven.PentagonUnion.Overlap.Slots6
