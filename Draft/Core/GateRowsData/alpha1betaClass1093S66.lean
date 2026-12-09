module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass1093S66

open GateTable

def small : List ℕ := GateBits.wordBlock 27 60 0x82a6add05286aa0a5011414956a828129ceeea109dd89193b94e7a7729b6cee48b59d184d13a2544c744a85ce849a59d0636935869eb6af0566d5ba64dab7405b56dedb6ad7d66d5aa50dab53ddb5656936ab2216d441179a7ebbd34fd46a69f9984d3f0829a7d0f134f9ed269e1184d3ab079a6b8b9340614267fdb4ccfd5e599eda0333d93de67b2634cf5f9b99eb9db33d72f2679cf34c9f10699397d1326999464d3324c9a6645934cc8326014f64ad7bac95af6d92b5ed3256bd9649aa68c9354cd926a99324d52f ++
      GateBits.wordBlock 27 30 0x3050233608cfdac1188bd81eb0ff03d61358f6147b1e9f57636d52ec68f9dd8d1f12a28ad854515ace89dfdb5127c03a22b53740f51ce810921d00e7aba01cabf40348ee4c9895498b9ba931224d260146a4c028541e0f0383ad49d073fc7a0e2551c1c4a6e

def bans : List PortPair := [(1,2),(1,3),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(3,6),(0,7),(2,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (911225344,⟨0,(0,0),[(0,2)],[]⟩),
  (1448096256,⟨0,(0,0),[(0,2)],[]⟩),
  (1984967168,⟨1,(6,0),[],[]⟩),
  (911487488,⟨0,(0,0),[(2,4)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨1,(6,0),[],[]⟩),
  (911290384,⟨0,(0,0),[(0,1)],[]⟩),
  (1448161296,⟨0,(0,0),[(0,1)],[]⟩),
  (1985032208,⟨0,(0,0),[(0,1)],[]⟩),
  (911486992,⟨0,(0,0),[(0,1)],[]⟩),
  (1448357904,⟨0,(0,0),[(0,1)],[]⟩),
  (1985228816,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (894448144,⟨0,(0,0),[(1,5)],[]⟩),
  (1968189968,⟨0,(0,0),[(1,5)],[]⟩),
  (911225360,⟨1,(3,0),[],[]⟩),
  (1448096272,⟨0,(0,0),[(0,1)],[]⟩),
  (1984967184,⟨1,(6,0),[],[]⟩),
  (1979789840,⟨0,(0,0),[(0,1)],[]⟩),
  (1917923856,⟨0,(0,0),[(1,2)],[]⟩),
  (911290896,⟨0,(0,0),[(1,2)],[]⟩),
  (1448161808,⟨0,(0,0),[(1,2)],[]⟩),
  (1985032720,⟨1,(6,0),[(1,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,1)],[]⟩),
  (844378640,⟨0,(0,0),[(1,2)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,2)],[]⟩),
  (1951674896,⟨0,(0,0),[(1,2)],[]⟩),
  (894710288,⟨0,(0,0),[(1,5)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,5)],[]⟩),
  (911487504,⟨1,(3,0),[],[]⟩),
  (1448358416,⟨1,(5,0),[],[]⟩),
  (1985229328,⟨1,(6,0),[(1,2)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 1093).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 1093) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 1093).kinds 66)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 1093) positive 4 small 66 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 1093).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 1093) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass1093S66
