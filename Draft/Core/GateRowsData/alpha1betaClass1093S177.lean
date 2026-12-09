module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass1093S177

open GateTable

def small : List ℕ := GateBits.wordBlock 28 9 0x914cb6c8bc3c6783fe8a57cd922876113586d4efa5669a3436593a456510318

def bans : List PortPair := [(1,2),(1,3),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(3,6),(0,7),(2,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1984967168,⟨0,(0,0),[(0,3)],[]⟩),
  (1951674880,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,3)],[]⟩),
  (1985020432,⟨0,(0,0),[(0,1)],[]⟩),
  (1951662608,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (1985028624,⟨0,(0,0),[(1,5)],[]⟩),
  (1985225232,⟨0,(0,0),[(1,4)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,1)],[]⟩),
  (1979789840,⟨0,(0,0),[(1,3)],[]⟩),
  (911290896,⟨0,(0,0),[(1,5)],[]⟩),
  (1985032720,⟨0,(0,0),[(0,5),(2,7)],[]⟩),
  (1946432016,⟨0,(0,0),[(1,3)],[]⟩),
  (1979986448,⟨0,(0,0),[(1,3)],[]⟩),
  (1951674896,⟨0,(0,0),[(1,3)],[]⟩),
  (911487504,⟨0,(0,0),[(1,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(1,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 1093).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 1093) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 1093).kinds 177)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 1093) positive 4 small 177 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 1093).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 1093) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass1093S177
