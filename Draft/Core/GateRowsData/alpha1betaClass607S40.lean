module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass607S40

open GateTable

def small : List ℕ := GateBits.wordBlock 24 60 0xb1d448b1c92eafc6dfae1b14adf4fdadcf79adaa88ada9f5ad5eed997e6b997af995639993563092e5a292e5a091878f913c87913c569116d290cbfb90a6777a8fb97674e774677e745dec73ed565f96715ba11b5ba1185b7b9f596e365968a95814ea57efc8577f3c5759b8575956573434457e2c4370c33b3b1f3b36563a7b502af54d22bfa91ea4d71ea31e1dc1ba0e399d0e14040c069b0bbb9a0a1ecb09f96308116207a0c80604bd05935f03d0f7038658 ++
      GateBits.wordBlock 24 3 0xb63a3db63a3cb5ef1a

def bans : List PortPair := [(0,2),(1,2),(1,3),(0,4),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(0,7),(1,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1179918848,⟨0,(0,0),[(0,4)],[]⟩),
  (1985225216,⟨0,(0,0),[(0,4)],[]⟩),
  (1112814080,⟨0,(0,0),[(0,4)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,4)],[]⟩),
  (1163145728,⟨0,(0,0),[(0,4)],[]⟩),
  (1968452096,⟨0,(0,0),[(0,4)],[]⟩),
  (1179922944,⟨0,(0,0),[(0,4)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,4)],[]⟩),
  (643039760,⟨0,(0,0),[(0,2)],[]⟩),
  (1179910672,⟨0,(0,0),[(0,2)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,2)],[]⟩),
  (1917919760,⟨0,(0,0),[(2,5)],[]⟩),
  (1968251408,⟨0,(0,0),[(2,5)],[]⟩),
  (1985028624,⟨0,(0,0),[(2,5)],[]⟩),
  (1979982352,⟨0,(0,0),[(0,7)],[]⟩),
  (1112810000,⟨0,(0,0),[(1,4)],[]⟩),
  (1918116368,⟨0,(0,0),[(1,4)],[]⟩),
  (1163141648,⟨0,(0,0),[(1,4)],[]⟩),
  (1968448016,⟨0,(0,0),[(1,4)],[]⟩),
  (1179918864,⟨1,(6,0),[],[]⟩),
  (1448354320,⟨0,(0,0),[(0,5)],[]⟩),
  (1985225232,⟨1,(6,0),[(1,7)],[]⟩),
  (637612560,⟨0,(0,0),[(0,2)],[]⟩),
  (1979789840,⟨0,(0,0),[(0,2)],[]⟩),
  (1917923856,⟨0,(0,0),[(2,5)],[]⟩),
  (1934701072,⟨0,(0,0),[(2,3)],[]⟩),
  (1968255504,⟨0,(0,0),[(2,5)],[]⟩),
  (642855440,⟨0,(0,0),[(0,2)],[]⟩),
  (1448161808,⟨0,(0,0),[(0,2)],[]⟩),
  (1985032720,⟨1,(6,0),[],[]⟩),
  (637809168,⟨0,(0,0),[(0,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,7)],[]⟩),
  (1112814096,⟨0,(0,0),[(1,4)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,4)],[]⟩),
  (1129591312,⟨0,(0,0),[(1,4)],[]⟩),
  (1934897680,⟨0,(0,0),[(1,4)],[]⟩),
  (1163145744,⟨0,(0,0),[(1,4)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,4)],[]⟩),
  (643052048,⟨0,(0,0),[(0,2)],[]⟩),
  (1179922960,⟨1,(6,0),[],[]⟩),
  (1448358416,⟨0,(0,0),[(0,5)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,7),(2,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 607).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 607) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 607).kinds 40)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 607) positive 4 small 40 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 607).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 607) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass607S40
