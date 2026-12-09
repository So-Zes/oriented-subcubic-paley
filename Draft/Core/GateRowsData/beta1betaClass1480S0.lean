module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass1480S0

open GateTable

def small : List ℕ := GateBits.wordBlock 22 18 0xb9360ee32b1b4a5b6b99ffad2dba6b54999feb24ee9a91b476407f174f5e9799585d3179719715a533d5cbff41ac4883589

def bans : List PortPair := [(0,2),(0,3),(1,3),(2,3),(2,4),(0,5),(4,5),(1,6),(1,7),(2,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1930703120,⟨0,(0,0),[(1,7)],[]⟩),
  (101986576,⟨0,(0,0),[(0,3)],[]⟩),
  (907292944,⟨0,(0,0),[(0,3)],[]⟩),
  (1981034768,⟨1,(1,4),[],[]⟩),
  (1398026512,⟨0,(0,0),[(1,5)],[]⟩),
  (1934897424,⟨0,(0,0),[(1,5)],[]⟩),
  (106180880,⟨0,(0,0),[(0,3)],[]⟩),
  (911487248,⟨0,(0,0),[(0,3)],[]⟩),
  (1448358160,⟨0,(0,0),[(1,5)],[]⟩),
  (1985229072,⟨0,(0,0),[(1,5)],[]⟩),
  (1968189968,⟨0,(0,0),[(0,3)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,3)],[]⟩),
  (102838800,⟨0,(0,0),[(0,3)],[]⟩),
  (908145168,⟨0,(0,0),[(0,3)],[]⟩),
  (1981886992,⟨0,(0,0),[(0,3)],[]⟩),
  (105984528,⟨0,(0,0),[(0,3)],[]⟩),
  (911290896,⟨0,(0,0),[(0,3)],[]⟩),
  (1985032720,⟨0,(0,0),[(0,3)],[]⟩),
  (1968386576,⟨1,(3,5),[],[]⟩),
  (1985163792,⟨0,(0,0),[(5,6)],[]⟩),
  (1930703376,⟨0,(0,0),[(1,2)],[]⟩),
  (101986832,⟨0,(0,0),[(0,3)],[]⟩),
  (907293200,⟨0,(0,0),[(0,3)],[]⟩),
  (1981035024,⟨1,(1,4),[],[]⟩),
  (1931751952,⟨0,(0,0),[(1,2)],[]⟩),
  (103035408,⟨0,(0,0),[(0,3)],[]⟩),
  (908341776,⟨0,(0,0),[(0,3)],[]⟩),
  (1982083600,⟨0,(0,0),[(1,2)],[]⟩),
  (1398026768,⟨0,(0,0),[(1,2)],[]⟩),
  (1934897680,⟨0,(0,0),[(1,2)],[]⟩),
  (1968452112,⟨0,(0,0),[(3,4)],[]⟩),
  (106181136,⟨0,(0,0),[(0,3)],[]⟩),
  (911487504,⟨0,(0,0),[(0,3)],[]⟩),
  (1448358416,⟨0,(0,0),[(1,5)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,3),(1,7)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 1480).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 1480) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 1480).kinds 0)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 1480) positive 4 small 0 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 1480).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 1480) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass1480S0
