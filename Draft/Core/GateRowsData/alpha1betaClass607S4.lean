module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass607S4

open GateTable

def small : List ℕ := GateBits.wordBlock 24 33 0xc7e380c7e372c7e371c7e35cc7e35ac7503bc1bcd5ab05bfa8f7aca8f798a8f795a8f790a8f78ea8d7c58c1ee68c1eb58c18f76f3b0b6b200e6b200d6b20046b20006b1ffd6ae06e546cbf546bfb54691c316eb0316e4e3162d20e68430e63110e5fe5

def bans : List PortPair := [(0,2),(1,2),(1,3),(0,4),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(0,7),(1,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985225216,⟨0,(0,0),[(0,2)],[]⟩),
  (643052032,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,2)],[]⟩),
  (643039760,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (1896096272,⟨0,(0,0),[(0,4)],[]⟩),
  (1912873488,⟨0,(0,0),[(0,4)],[]⟩),
  (1979982352,⟨0,(0,0),[(0,4)],[]⟩),
  (1901339152,⟨0,(0,0),[(0,4)],[]⟩),
  (1918116368,⟨0,(0,0),[(0,4)],[]⟩),
  (1985225232,⟨0,(0,0),[(1,2)],[]⟩),
  (553923088,⟨0,(0,0),[(0,4)],[]⟩),
  (1896100368,⟨0,(0,0),[(0,4)],[]⟩),
  (1912877584,⟨0,(0,0),[(0,4)],[]⟩),
  (587477520,⟨0,(0,0),[(0,4)],[]⟩),
  (1929654800,⟨0,(0,0),[(0,4)],[]⟩),
  (637809168,⟨0,(0,0),[(0,4)],[]⟩),
  (1174680080,⟨0,(0,0),[(0,4)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,4)],[]⟩),
  (559165968,⟨0,(0,0),[(0,4)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,4)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,4)],[]⟩),
  (592720400,⟨0,(0,0),[(0,4)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,4)],[]⟩),
  (643052048,⟨0,(0,0),[(1,2)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,4)],[]⟩),
  (1448358416,⟨0,(0,0),[(0,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,7),(1,2)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 607).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 607) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 607).kinds 4)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 607) positive 4 small 4 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 607).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 607) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass607S4
