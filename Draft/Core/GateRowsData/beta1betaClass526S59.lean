module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass526S59

open GateTable

def small : List ℕ := GateBits.wordBlock 26 33 0x30b9c13c2e456ef0c4fcbc3093ad40becb4d4cd2d00e60aecab82bb2584a62df4e97ce20a58aeda81b8c0a04e76a79bdaf9923c92648982992260664897299225b664896b981b062606955981a552606947981a50e60693f979926e5e593e97964c25e592d979649a5e5924

def bans : List PortPair := [(0,2),(1,2),(0,3),(1,3),(2,3),(1,4),(2,4),(1,5),(3,5),(4,5),(0,6),(4,6),(5,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (639906304,⟨0,(0,0),[(0,3)],[]⟩),
  (1176777216,⟨0,(0,0),[(0,3)],[]⟩),
  (1982083584,⟨0,(0,0),[(0,3)],[]⟩),
  (1112814080,⟨0,(0,0),[(0,3)],[]⟩),
  (1381249536,⟨0,(0,0),[(0,3)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,3)],[]⟩),
  (1934897664,⟨0,(0,0),[(0,3)],[]⟩),
  (643052032,⟨0,(0,0),[(0,3)],[]⟩),
  (1179922944,⟨0,(0,0),[(0,3)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,3)],[]⟩),
  (1981821456,⟨0,(0,0),[(0,2)],[]⟩),
  (1917858320,⟨0,(0,0),[(0,2)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,2)],[]⟩),
  (1912877584,⟨0,(0,0),[(0,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,2)],[]⟩),
  (639906320,⟨0,(0,0),[(0,1)],[]⟩),
  (1176777232,⟨0,(0,0),[(0,1)],[]⟩),
  (1982083600,⟨0,(0,0),[(2,4)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,1)],[]⟩),
  (1112814096,⟨0,(0,0),[(0,1)],[]⟩),
  (1381249552,⟨0,(0,0),[(0,1)],[]⟩),
  (1918120464,⟨0,(0,0),[(2,4)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,3)],[]⟩),
  (643052048,⟨0,(0,0),[(0,1)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,1)],[]⟩),
  (1448358416,⟨0,(0,0),[(0,1)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,6),(1,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 526).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 526) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 526).kinds 59)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 526) positive 4 small 59 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 526).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 526) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass526S59
