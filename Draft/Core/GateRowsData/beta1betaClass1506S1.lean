module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass1506S1

open GateTable

def small : List ℕ := GateBits.wordBlock 24 51 0x918d29908123905b9f9033978bcb6989eba389b35d899b93849d24844f6783bf7d83bf7a8399d1835f06835c5182249981ff1581e74b7d21227c9b1f7c885d7c6b8b76409a756cda755a1875456574d41574239e7423997410c873fb7e73f35f6ec4986da5d06d328f6cfa496cf0086c976e6c97686c4c406c47056c419b6712fe67105066fd8e66044a65d6bc65cc046570e1656b85654601

def bans : List PortPair := [(0,2),(1,2),(0,4),(3,4),(0,5),(1,5),(2,5),(4,5),(1,6),(1,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1381118464,⟨0,(0,0),[(0,5)],[]⟩),
  (1917989376,⟨0,(0,0),[(0,5)],[]⟩),
  (1448227328,⟨0,(0,0),[(0,5)],[]⟩),
  (1985098240,⟨0,(0,0),[(0,5)],[]⟩),
  (1381249536,⟨0,(0,0),[(0,5)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,5)],[]⟩),
  (1414803968,⟨0,(0,0),[(0,5)],[]⟩),
  (1951674880,⟨0,(0,0),[(0,5)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,5)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,5)],[]⟩),
  (609485328,⟨0,(0,0),[(1,2)],[]⟩),
  (1414791696,⟨0,(0,0),[(1,2)],[]⟩),
  (1951662608,⟨0,(0,0),[(1,2)],[]⟩),
  (643039760,⟨0,(0,0),[(1,2)],[]⟩),
  (1448346128,⟨0,(0,0),[(1,2)],[]⟩),
  (1985217040,⟨0,(0,0),[(1,2)],[]⟩),
  (1884557840,⟨0,(0,0),[(0,4)],[]⟩),
  (1951666704,⟨0,(0,0),[(0,4)],[]⟩),
  (1985221136,⟨0,(0,0),[(0,4)],[]⟩),
  (1884561936,⟨0,(0,0),[(0,4)],[]⟩),
  (1951670800,⟨0,(0,0),[(2,5)],[]⟩),
  (1985225232,⟨0,(0,0),[(2,5)],[]⟩),
  (38941200,⟨0,(0,0),[(0,1)],[]⟩),
  (1381118480,⟨0,(0,0),[(0,1)],[]⟩),
  (1917989392,⟨0,(0,0),[(0,5)],[]⟩),
  (106050064,⟨0,(0,0),[(0,1)],[]⟩),
  (1448227344,⟨0,(0,0),[(0,1)],[]⟩),
  (1985098256,⟨0,(0,0),[(0,5)],[]⟩),
  (1882468880,⟨0,(0,0),[(0,4)],[]⟩),
  (1949577744,⟨0,(0,0),[(2,3)],[]⟩),
  (1983132176,⟨0,(0,0),[(2,3)],[]⟩),
  (1884566032,⟨0,(0,0),[(0,4)],[]⟩),
  (39072272,⟨0,(0,0),[(0,1)],[]⟩),
  (1381249552,⟨0,(0,0),[(0,1)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,5)],[]⟩),
  (55849488,⟨0,(0,0),[(0,4)],[]⟩),
  (1129591312,⟨0,(0,0),[(0,4)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,4)],[]⟩),
  (72626704,⟨0,(0,0),[(0,1)],[]⟩),
  (609497616,⟨0,(0,0),[(0,3)],[]⟩),
  (1414803984,⟨0,(0,0),[(1,5)],[]⟩),
  (1951674896,⟨1,(3,4),[],[]⟩),
  (106181136,⟨0,(0,0),[(1,5)],[]⟩),
  (643052048,⟨0,(0,0),[(0,3)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,4)],[]⟩),
  (1448358416,⟨0,(0,0),[(1,5)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,4),(1,7)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 1506).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 1506) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 1506).kinds 1)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 1506) positive 4 small 1 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 1506).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 1506) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass1506S1
