module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass607S23

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0xc58679715f4eabfeee5afdae2dbe64d6ef986b9be4ed0ae9c259ba6f88ee7b0bab9e2d52e78b3fb8e57a2dd63b9b758d5edd3dd3b73351edca825b7208feccb760b22723ac066eab017c46bfc942ac11b1ab046b8abf5876adc8b4aa6bff6a9ade2a8fc422a3a631a8e02b6a3807ca8cd5d2a30ff0a4d95a29161c2a455ffe8d3d2da33c8c28cf229a1c4c22871275a1bb61286c800a1a87a68657749da0f0e76391e9d1daf274056a9c9a54e71f8c59c042ca6feb5c9b93a066e037a9afd8466bd08a ++
      GateBits.wordBlock 26 3 0x3206ca4c60dc03162997

def bans : List PortPair := [(0,2),(1,2),(1,3),(0,4),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(3,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1951670784,⟨0,(0,0),[(0,4)],[]⟩),
  (1985225216,⟨0,(0,0),[(0,4)],[]⟩),
  (609497600,⟨0,(0,0),[(0,4)],[]⟩),
  (1414803968,⟨0,(0,0),[(0,4)],[]⟩),
  (1951674880,⟨0,(0,0),[(0,4)],[]⟩),
  (643052032,⟨0,(0,0),[(0,4)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,4)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,4)],[]⟩),
  (1918108176,⟨0,(0,0),[(0,2)],[]⟩),
  (1951662608,⟨0,(0,0),[(0,2)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,2)],[]⟩),
  (642851344,⟨0,(0,0),[(2,5)],[]⟩),
  (1448157712,⟨0,(0,0),[(2,5)],[]⟩),
  (1985028624,⟨0,(0,0),[(2,5)],[]⟩),
  (1979982352,⟨0,(0,0),[(0,6)],[]⟩),
  (609493520,⟨0,(0,0),[(1,4)],[]⟩),
  (1414799888,⟨0,(0,0),[(1,4)],[]⟩),
  (1951670800,⟨1,(0,7),[],[]⟩),
  (1968448016,⟨0,(0,0),[(0,5)],[]⟩),
  (643047952,⟨0,(0,0),[(1,4)],[]⟩),
  (1448354320,⟨0,(0,0),[(1,4)],[]⟩),
  (1985225232,⟨2,(0,6),[(1,4)],[(2,4)]⟩),
  (1912680976,⟨0,(0,0),[(0,2)],[]⟩),
  (1979789840,⟨0,(0,0),[(0,2)],[]⟩),
  (1917923856,⟨0,(0,0),[(0,2)],[]⟩),
  (1968255504,⟨0,(0,0),[(0,2)],[]⟩),
  (642855440,⟨0,(0,0),[(2,5)],[]⟩),
  (911290896,⟨0,(0,0),[(2,3)],[]⟩),
  (1448161808,⟨0,(0,0),[(2,5)],[]⟩),
  (1985032720,⟨1,(0,7),[],[]⟩),
  (1912877584,⟨0,(0,0),[(0,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,6)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,2)],[]⟩),
  (609497616,⟨0,(0,0),[(1,4)],[]⟩),
  (877933072,⟨0,(0,0),[(1,4)],[]⟩),
  (1414803984,⟨0,(0,0),[(1,4)],[]⟩),
  (1951674896,⟨1,(0,7),[],[]⟩),
  (1968452112,⟨0,(0,0),[(0,5)],[]⟩),
  (643052048,⟨0,(0,0),[(1,4)],[]⟩),
  (911487504,⟨0,(0,0),[(1,4)],[]⟩),
  (1448358416,⟨0,(0,0),[(1,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,6),(2,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 607).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 607) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 607).kinds 23)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 607) positive 4 small 23 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 607).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 607) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass607S23
