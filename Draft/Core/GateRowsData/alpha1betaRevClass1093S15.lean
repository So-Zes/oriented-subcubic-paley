module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass1093S15

open GateTable

def small : List ℕ := GateBits.wordBlock 28 21 0xc7f1042c5f3bb7c5f3b99bf1bf97bebd932bebd905b9065eab9065dbb9065bdb9065a1b14ab3ab04c3a6b04c397abc1c52abc1c43abc1c35abc1c25a51f786a51f777a51f759a51f74e

def bans : List PortPair := [(1,2),(1,3),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(3,6),(0,7),(2,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1968451600,⟨0,(0,0),[(1,3)],[]⟩),
  (1448357904,⟨0,(0,0),[(1,3)],[]⟩),
  (1985228816,⟨0,(0,0),[(1,3)],[]⟩),
  (1985028624,⟨0,(0,0),[(1,5)],[]⟩),
  (1985225232,⟨0,(0,0),[(1,4)],[]⟩),
  (844182032,⟨0,(0,0),[(1,5)],[]⟩),
  (1917923856,⟨0,(0,0),[(1,5)],[]⟩),
  (911290896,⟨0,(0,0),[(1,5)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,5)],[]⟩),
  (844378640,⟨0,(0,0),[(1,4)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,4)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,2)],[]⟩),
  (911487504,⟨0,(0,0),[(1,4)],[]⟩),
  (1448358416,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,2),(1,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 1093).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 1093) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 1093).kinds 15)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 1093) positive 4 small 15 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 1093).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 1093) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass1093S15
