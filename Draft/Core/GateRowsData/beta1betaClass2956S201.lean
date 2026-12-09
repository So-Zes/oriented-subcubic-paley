module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass2956S201

open GateTable

def small : List ℕ := GateBits.wordBlock 28 21 0x90e5b31907605690760298abe24989de73789de6dd8205d578205d488205d288205d0c7c6da207c6d9d57ad78f675335c375335b375335a575335966cfe6376cfe62c6cfe60e6cfe5ff

def bans : List PortPair := [(0,2),(0,3),(2,3),(0,4),(2,4),(0,5),(3,5),(4,5),(1,6),(2,6),(4,6),(1,7),(3,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1982018064,⟨0,(0,0),[(0,3)],[]⟩),
  (626209296,⟨0,(0,0),[(0,3)],[]⟩),
  (1968386576,⟨0,(0,0),[(0,3)],[]⟩),
  (642986512,⟨0,(0,0),[(0,3)],[]⟩),
  (1985163792,⟨0,(0,0),[(0,3)],[]⟩),
  (1880371728,⟨0,(0,0),[(0,7)],[]⟩),
  (101986832,⟨0,(0,0),[(0,6)],[]⟩),
  (1981035024,⟨0,(0,0),[(2,4)],[]⟩),
  (1982083600,⟨0,(0,0),[(0,3)],[]⟩),
  (1884566032,⟨0,(0,0),[(0,7)],[]⟩),
  (626274832,⟨0,(0,0),[(0,3)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,3)],[]⟩),
  (106181136,⟨0,(0,0),[(0,6)],[]⟩),
  (643052048,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,3),(1,5)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 2956).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 2956) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 2956).kinds 201)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 2956) positive 4 small 201 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 2956).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 2956) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass2956S201
