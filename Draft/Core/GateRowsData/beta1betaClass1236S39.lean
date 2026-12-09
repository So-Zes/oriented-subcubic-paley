module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass1236S39

open GateTable

def small : List ℕ := GateBits.wordBlock 24 57 0xc90cf5c8f7b1c8f0cec8efa8c8e4efc8e23fc8c1edc8bcbbc8b762c1461fc1335dc130a0c12897c1202ac11ddec11b2ec0f5aac0f051b9a4a2b9a4a1b963d2b7ffdcb7599db1f83fb1ecc7b1eaddb1b80ab1ad37b1a27eb19286b18fbcb18d13ab481aaa24f2aa03b3aa03afa92005a2d56fa286d9a27510a2750ea20c9a9adc479adbe59ad6eb9ad6899ad5479ad27c9ad1b89ac7c49ac7009ac1ce9aaa3a9aa9149aa78c9aa6669a9d8a

def bans : List PortPair := [(0,2),(1,2),(3,4),(0,5),(4,5),(0,6),(5,6),(1,7),(3,7)]

def plans : List (ℕ × ClassPlan) := [
  (1984967168,⟨0,(0,0),[(0,2)],[]⟩),
  (1985098240,⟨0,(0,0),[(0,2)],[]⟩),
  (1951674880,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,2)],[]⟩),
  (1985090064,⟨0,(0,0),[(0,5)],[]⟩),
  (1985221136,⟨0,(0,0),[(0,5)],[]⟩),
  (1985028624,⟨0,(0,0),[(0,5)],[]⟩),
  (1985225232,⟨0,(0,0),[(0,5)],[]⟩),
  (1901081104,⟨0,(0,0),[(1,2)],[]⟩),
  (1917858320,⟨0,(0,0),[(1,2)],[]⟩),
  (1984967184,⟨0,(0,0),[(1,2)],[]⟩),
  (592523792,⟨0,(0,0),[(0,5)],[]⟩),
  (1934701072,⟨0,(0,0),[(0,5)],[]⟩),
  (642855440,⟨0,(0,0),[(0,5)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,2)],[]⟩),
  (592589328,⟨0,(0,0),[(0,5)],[]⟩),
  (1934766608,⟨0,(0,0),[(0,5)],[]⟩),
  (642920976,⟨0,(0,0),[(0,5)],[]⟩),
  (1985098256,⟨1,(5,6),[],[]⟩),
  (1931751952,⟨0,(0,0),[(0,2)],[]⟩),
  (1982083600,⟨0,(0,0),[(0,2)],[]⟩),
  (1901343248,⟨0,(0,0),[(1,2)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,2)],[]⟩),
  (592720400,⟨0,(0,0),[(0,5)],[]⟩),
  (1129591312,⟨0,(0,0),[(0,5)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,5)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,1)],[]⟩),
  (643052048,⟨0,(0,0),[(0,5)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,5)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,5),(1,2)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 1236).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 1236) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 1236).kinds 39)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 1236) positive 4 small 39 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 1236).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 1236) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass1236S39
