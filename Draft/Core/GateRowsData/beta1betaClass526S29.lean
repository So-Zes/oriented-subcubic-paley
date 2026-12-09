module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass526S29

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0x96a30525a8b729698e8e5a3ade8f196423c161f8f058323c15f78ef14aa3b9d5b8edd3de20c91f8749d1a1caeaf872b86a1489468521b461484e78520fca147caf851f1fa147c4d851eee9feb0fd7fa263dfe389a7f8432dfe10747f841b5fde7d2784bbd9dfeab577c887ddf21be76c5cc1db12c776c4a59db120376c4685db0f0676c342ddb0cda7224089c14c707016dd9c05b426f96d8dbe56aa6f95175be53ca6f94da1be53376f945fdbe50ec6bb443dac961b6a0cbb9a286286897895a20e26 ++
      GateBits.wordBlock 26 3 0x25adc6796acf5a5a8c22

def bans : List PortPair := [(0,2),(1,2),(0,3),(1,3),(2,3),(1,4),(2,4),(1,5),(3,5),(4,5),(0,6),(4,6),(5,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1918054912,⟨0,(0,0),[(0,2)],[]⟩),
  (1985163776,⟨0,(0,0),[(0,2)],[]⟩),
  (1982083584,⟨0,(0,0),[(0,6)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,6)],[]⟩),
  (1931489808,⟨0,(0,0),[(0,3)],[]⟩),
  (1981821456,⟨0,(0,0),[(0,3)],[]⟩),
  (324022800,⟨0,(0,0),[(0,3)],[]⟩),
  (592458256,⟨0,(0,0),[(0,3)],[]⟩),
  (1934635536,⟨0,(0,0),[(0,3)],[]⟩),
  (374354448,⟨0,(0,0),[(0,3)],[]⟩),
  (642789904,⟨0,(0,0),[(0,3)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,3)],[]⟩),
  (371405328,⟨0,(0,0),[(1,2)],[]⟩),
  (639840784,⟨0,(0,0),[(1,2)],[]⟩),
  (1982018064,⟨0,(0,0),[(1,2)],[]⟩),
  (1901277712,⟨0,(0,0),[(0,1)],[]⟩),
  (1918054928,⟨0,(0,0),[(0,1)],[]⟩),
  (374551056,⟨0,(0,0),[(1,2)],[]⟩),
  (642986512,⟨0,(0,0),[(1,2)],[]⟩),
  (1448292880,⟨0,(0,0),[(1,2)],[]⟩),
  (1985163792,⟨1,(0,7),[],[]⟩),
  (1912877584,⟨0,(0,0),[(0,2)],[]⟩),
  (1929654800,⟨0,(0,0),[(0,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,2)],[]⟩),
  (1898197520,⟨0,(0,0),[(0,1)],[]⟩),
  (321139216,⟨0,(0,0),[(1,2)],[]⟩),
  (589574672,⟨0,(0,0),[(1,2)],[]⟩),
  (1931751952,⟨1,(0,7),[],[]⟩),
  (371470864,⟨0,(0,0),[(1,2)],[]⟩),
  (639906320,⟨0,(0,0),[(1,2)],[]⟩),
  (1982083600,⟨2,(0,6),[(1,2)],[(2,3)]⟩),
  (1901343248,⟨0,(0,0),[(0,1)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,2)],[]⟩),
  (324284944,⟨0,(0,0),[(1,2)],[]⟩),
  (592720400,⟨0,(0,0),[(1,2)],[]⟩),
  (1398026768,⟨0,(0,0),[(1,2)],[]⟩),
  (1934897680,⟨1,(0,7),[],[]⟩),
  (374616592,⟨0,(0,0),[(1,2)],[]⟩),
  (643052048,⟨0,(0,0),[(1,2)],[]⟩),
  (1448358416,⟨0,(0,0),[(1,2)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,6),(2,5)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 526).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 526) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 526).kinds 29)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 526) positive 4 small 29 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 526).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 526) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass526S29
