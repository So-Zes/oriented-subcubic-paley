module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass1498S33

open GateTable

def small : List ℕ := GateBits.wordBlock 26 51 0x247984991e606244cc978b9a0a62489a789225160e25c5838958e0d6a31835a73e09bd8a826eb7e09bada826eb6209bac5825294e07b0527ccc569ecdd047b37101d420027412519d049157408f09d02391738e24dcdf85a737b685cdeda0737b62dcded7e6dd9339b744996dcfd29b73f476dcfd01b73f3c6cca8a5b1a5f66c694c9b1356a6c4d2999aabd366aae999aaba26599b25966607659981594c6ce65319b594c66c

def bans : List PortPair := [(0,2),(0,3),(1,3),(2,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(1,6),(1,7),(2,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1982083584,⟨0,(0,0),[(2,4)],[]⟩),
  (1448358400,⟨0,(0,0),[(2,4)],[]⟩),
  (1985229312,⟨0,(0,0),[(2,4)],[]⟩),
  (1934897424,⟨0,(0,0),[(1,4)],[]⟩),
  (1968451856,⟨0,(0,0),[(1,4)],[]⟩),
  (1985229072,⟨0,(0,0),[(1,4)],[]⟩),
  (1934701072,⟨0,(0,0),[(1,2)],[]⟩),
  (1968255504,⟨0,(0,0),[(1,2)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,2)],[]⟩),
  (1914974736,⟨0,(0,0),[(1,3)],[]⟩),
  (1948529168,⟨0,(0,0),[(1,3)],[]⟩),
  (103035408,⟨0,(0,0),[(2,4)],[]⟩),
  (908341776,⟨0,(0,0),[(1,3)],[]⟩),
  (1982083600,⟨0,(0,0),[(1,3),(2,4)],[]⟩),
  (1884566032,⟨0,(0,0),[(1,7)],[]⟩),
  (1381249552,⟨0,(0,0),[(1,3)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,3)],[]⟩),
  (1934897680,⟨0,(0,0),[(1,2)],[]⟩),
  (1414803984,⟨0,(0,0),[(1,3)],[]⟩),
  (1951674896,⟨0,(0,0),[(1,3)],[]⟩),
  (1968452112,⟨0,(0,0),[(2,4)],[]⟩),
  (106181136,⟨0,(0,0),[(2,4)],[]⟩),
  (911487504,⟨0,(0,0),[(1,3)],[]⟩),
  (1448358416,⟨0,(0,0),[(2,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(1,3),(2,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 1498).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 1498) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 1498).kinds 33)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 1498) positive 4 small 33 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 1498).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 1498) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass1498S33
