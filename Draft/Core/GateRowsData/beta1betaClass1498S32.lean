module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass1498S32

open GateTable

def small : List ℕ := GateBits.wordBlock 24 33 0xae7365ae68ad93c1e393bf357be19275d71e737c145e72c75e6d6b4223f83e74db39bece2196a11f3b191ce0be0c62110c62030c62020c61ed0c61eb0a51f20a51de0a51db0a51d60a51d40841eb0631be0631bd0631b40631b00631ad0422650211de

def bans : List PortPair := [(0,2),(0,3),(1,3),(2,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(1,6),(1,7),(2,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1914974720,⟨0,(0,0),[(0,3)],[]⟩),
  (1948529152,⟨0,(0,0),[(0,3)],[]⟩),
  (1982083584,⟨0,(0,0),[(0,3)],[]⟩),
  (1381249536,⟨0,(0,0),[(0,3)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,3)],[]⟩),
  (1414803968,⟨0,(0,0),[(0,3)],[]⟩),
  (1951674880,⟨0,(0,0),[(0,3)],[]⟩),
  (1968452096,⟨0,(0,0),[(0,3)],[]⟩),
  (911487488,⟨0,(0,0),[(0,3)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,3)],[]⟩),
  (1448358160,⟨0,(0,0),[(1,4)],[]⟩),
  (1985229072,⟨0,(0,0),[(1,4)],[]⟩),
  (1981886992,⟨0,(0,0),[(1,2)],[]⟩),
  (1448161808,⟨0,(0,0),[(1,2)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,2)],[]⟩),
  (1914974736,⟨0,(0,0),[(0,1)],[]⟩),
  (1948529168,⟨0,(0,0),[(0,1)],[]⟩),
  (1982083600,⟨0,(0,0),[(2,4)],[]⟩),
  (1381249552,⟨0,(0,0),[(0,1)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,1)],[]⟩),
  (1414803984,⟨0,(0,0),[(0,1)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,1)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,1)],[]⟩),
  (106181136,⟨0,(0,0),[(0,1)],[]⟩),
  (911487504,⟨0,(0,0),[(1,3)],[]⟩),
  (1448358416,⟨0,(0,0),[(2,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,3),(1,7)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 1498).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 1498) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 1498).kinds 32)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 1498) positive 4 small 32 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 1498).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 1498) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass1498S32
