module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass2956S80

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0x907a2f641e8bb907a2ea41e7c490546d240bba4902968a40a570900bbda3ef974771c57dd43c7f73e981dcfa5e173c11edcc954362b8ae1835ad75f2f7497b91b25b4adbd6990175a6341d6311f4585609d5cc1b857306bd5c9db356e25615add1a56b74655add1656b74515adb83566bd8d59195341bf420ee5e683a77580e8a5c439fe368e7f8bc25038a883a46a1d95ef47657ae1d4525874a0fa0c62c5829589b09044782122ce063b7b8143e5b042e7ec0a44e60220ad802a78e005f16c00e3e6 ++
      GateBits.wordBlock 26 30 0xb701e12d5a037b4a0fded28333b329d5ec5d81cb0865cebd6077aee791eb56e61ad5b982b56e5fad5b972b56b33ad3548eb4ccd0ad332deb312f3ac97042b1e6d39c2ac5262bc3a97ea6f259c35a94acd92521d549236942470ca491c2c7241e8c0

def bans : List PortPair := [(0,2),(0,3),(2,3),(0,4),(2,4),(0,5),(3,5),(4,5),(1,6),(2,6),(4,6),(1,7),(3,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985163776,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,4)],[]⟩),
  (1985229072,⟨0,(0,0),[(0,1)],[]⟩),
  (105976336,⟨0,(0,0),[(1,5)],[]⟩),
  (642847248,⟨0,(0,0),[(0,2)],[]⟩),
  (1985024528,⟨1,(6,1),[],[]⟩),
  (542380560,⟨0,(0,0),[(0,4)],[]⟩),
  (1884557840,⟨0,(0,0),[(0,4)],[]⟩),
  (106172944,⟨0,(0,0),[(1,4)],[]⟩),
  (643043856,⟨1,(2,1),[],[]⟩),
  (1985221136,⟨1,(6,1),[],[]⟩),
  (105984528,⟨0,(0,0),[(1,3)],[]⟩),
  (642855440,⟨0,(0,0),[(3,5)],[]⟩),
  (1985032720,⟨1,(6,1),[],[]⟩),
  (101921296,⟨0,(0,0),[(1,3)],[]⟩),
  (638792208,⟨0,(0,0),[(0,2)],[]⟩),
  (1980969488,⟨0,(0,0),[(1,3)],[]⟩),
  (1968386576,⟨0,(0,0),[(0,2)],[]⟩),
  (106115600,⟨0,(0,0),[(3,5)],[]⟩),
  (642986512,⟨0,(0,0),[(0,2)],[]⟩),
  (1985163792,⟨1,(6,1),[(0,2)],[]⟩),
  (101986832,⟨0,(0,0),[(1,3)],[]⟩),
  (638857744,⟨0,(0,0),[(0,2)],[]⟩),
  (1981035024,⟨0,(0,0),[(1,3)],[]⟩),
  (542388752,⟨0,(0,0),[(0,4)],[]⟩),
  (1884566032,⟨0,(0,0),[(0,4)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,2)],[]⟩),
  (626274832,⟨0,(0,0),[(4,5)],[]⟩),
  (1968452112,⟨0,(0,0),[(4,5)],[]⟩),
  (106181136,⟨1,(0,1),[],[]⟩),
  (643052048,⟨1,(2,1),[],[]⟩),
  (1985229328,⟨1,(6,1),[(0,2)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 2956).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 2956) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 2956).kinds 80)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 2956) positive 4 small 80 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 2956).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 2956) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass2956S80
