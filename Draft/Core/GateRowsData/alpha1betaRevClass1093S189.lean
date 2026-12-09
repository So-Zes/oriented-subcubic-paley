module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass1093S189

open GateTable

def small : List ℕ := GateBits.wordBlock 28 60 0x7fb571f7fa35b77f8f2047f85b077f85af877f92a877f927f77efc6f77d620f77d50737050594705057b703ed5c703e1e0702ad546aaf58c6aae01c6aadb846aabff46aab53c6aab0a46a91c646a886546a7c2546a76c94699c7dc6991ad4698b1f0698a7386989c806989a34698871069884c46976f9c696e2bc6921d67691b547691951f6918a6769186936917faf6917bdb690f14768fb9ab68ec323689e1a3689e1a0689e19f689e19e6894af96894af86894af76894af5688b5836881d426881d416881d406881d3e6878730686f2b8 ++
      GateBits.wordBlock 28 30 0x96beae896b8b2496a5d8c96a5d6e969a8189536404953634095343dc9519f8895109788f8a86c8f811988f810108f7d1488f77c4c8f0674c8f067178efb29c8ef476c8eea2b7874acb0874aca08742094873f800873809080bcc5b80bca0f80b947780a9f77808dd47

def bans : List PortPair := [(1,2),(1,3),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(3,6),(0,7),(2,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (911225344,⟨0,(0,0),[(0,2)],[]⟩),
  (1448096256,⟨0,(0,0),[(0,2)],[]⟩),
  (1984967168,⟨1,(0,6),[],[]⟩),
  (911487488,⟨0,(0,0),[(2,4)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨1,(0,6),[],[]⟩),
  (911290384,⟨0,(0,0),[(0,1)],[]⟩),
  (1448161296,⟨0,(0,0),[(0,1)],[]⟩),
  (1985032208,⟨0,(0,0),[(0,1)],[]⟩),
  (911486992,⟨0,(0,0),[(0,1)],[]⟩),
  (1448357904,⟨0,(0,0),[(0,1)],[]⟩),
  (1985228816,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (894448144,⟨0,(0,0),[(1,5)],[]⟩),
  (1968189968,⟨0,(0,0),[(1,5)],[]⟩),
  (911225360,⟨1,(0,3),[],[]⟩),
  (1448096272,⟨0,(0,0),[(0,1)],[]⟩),
  (1984967184,⟨1,(0,6),[],[]⟩),
  (1979789840,⟨0,(0,0),[(0,1)],[]⟩),
  (1917923856,⟨0,(0,0),[(1,2)],[]⟩),
  (911290896,⟨0,(0,0),[(1,2)],[]⟩),
  (1448161808,⟨0,(0,0),[(1,2)],[]⟩),
  (1985032720,⟨1,(0,6),[(1,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,1)],[]⟩),
  (844378640,⟨0,(0,0),[(1,2)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,2)],[]⟩),
  (1951674896,⟨0,(0,0),[(1,2)],[]⟩),
  (894710288,⟨0,(0,0),[(1,5)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,5)],[]⟩),
  (911487504,⟨1,(0,3),[],[]⟩),
  (1448358416,⟨1,(0,5),[],[]⟩),
  (1985229328,⟨1,(0,6),[(1,2)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 1093).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 1093) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 1093).kinds 189)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 1093) positive 4 small 189 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 1093).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 1093) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass1093S189
