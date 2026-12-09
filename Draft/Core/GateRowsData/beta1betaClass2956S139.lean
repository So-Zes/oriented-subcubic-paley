module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass2956S139

open GateTable

def small : List ℕ := GateBits.wordBlock 28 9 0xb5fbf68b4cd02ba684c41a5ed222a048edf9ec8ffc9942e6598283bc979abbd

def bans : List PortPair := [(0,2),(0,3),(2,3),(0,4),(2,4),(0,5),(3,5),(4,5),(1,6),(2,6),(4,6),(1,7),(3,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985163776,⟨0,(0,0),[(2,3)],[]⟩),
  (1934897664,⟨0,(0,0),[(2,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(2,3)],[]⟩),
  (1985163536,⟨0,(0,0),[(1,3)],[]⟩),
  (1934897424,⟨0,(0,0),[(1,3)],[]⟩),
  (1985229072,⟨0,(0,0),[(1,3)],[]⟩),
  (1985024528,⟨0,(0,0),[(1,2)],[]⟩),
  (1985221136,⟨0,(0,0),[(1,2)],[]⟩),
  (1934701072,⟨0,(0,0),[(1,2)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,2)],[]⟩),
  (1982018064,⟨0,(0,0),[(0,3)],[]⟩),
  (642986512,⟨0,(0,0),[(0,3)],[]⟩),
  (1985163792,⟨0,(0,0),[(0,1),(5,7)],[]⟩),
  (1982083600,⟨0,(0,0),[(0,3)],[]⟩),
  (1934897680,⟨0,(0,0),[(2,3)],[]⟩),
  (643052048,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(3,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 2956).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 2956) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 2956).kinds 139)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 2956) positive 4 small 139 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 2956).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 2956) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass2956S139
