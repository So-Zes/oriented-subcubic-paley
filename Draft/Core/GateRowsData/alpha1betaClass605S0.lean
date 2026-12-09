module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass605S0

open GateTable

def small : List ℕ := GateBits.wordBlock 23 18 0x2d3e365a7b77ae2fa558d8d682e83d05c74911a6f1f46fdfe56f2dc1b55b8308ae2fa558de327971d35f3d6002e38002e38002fc

def bans : List PortPair := [(1,2),(1,3),(0,4),(3,4),(2,5),(3,5),(4,5),(0,6),(0,7),(1,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1179918848,⟨0,(0,0),[(0,2)],[]⟩),
  (1448354304,⟨0,(0,0),[(0,2)],[]⟩),
  (1985225216,⟨0,(0,0),[(0,2)],[]⟩),
  (1179922944,⟨0,(0,0),[(0,2)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,2)],[]⟩),
  (1951662096,⟨0,(0,0),[(0,7)],[]⟩),
  (1179910160,⟨0,(0,0),[(0,1)],[]⟩),
  (1448345616,⟨0,(0,0),[(0,1)],[]⟩),
  (1985216528,⟨1,(0,1),[],[]⟩),
  (1951674384,⟨0,(0,0),[(0,3)],[]⟩),
  (1179922448,⟨0,(0,0),[(0,1)],[]⟩),
  (1448357904,⟨0,(0,0),[(0,1)],[]⟩),
  (1985228816,⟨1,(0,1),[],[]⟩),
  (609485328,⟨0,(0,0),[(0,2)],[]⟩),
  (1951662608,⟨0,(0,0),[(0,2)],[]⟩),
  (643039760,⟨0,(0,0),[(0,2)],[]⟩),
  (1179910672,⟨0,(0,0),[(0,1)],[]⟩),
  (1448346128,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,2)],[]⟩),
  (1951670800,⟨0,(0,0),[(0,2)],[]⟩),
  (1179918864,⟨0,(0,0),[(0,1)],[]⟩),
  (1448354320,⟨0,(0,0),[(0,1)],[]⟩),
  (1985225232,⟨0,(0,0),[(0,2)],[]⟩),
  (1917923856,⟨1,(1,2),[],[]⟩),
  (1985032720,⟨0,(0,0),[(2,6)],[]⟩),
  (1913926160,⟨0,(0,0),[(1,4)],[]⟩),
  (1981035024,⟨0,(0,0),[(1,4)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,4)],[]⟩),
  (609497616,⟨0,(0,0),[(0,2)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,2)],[]⟩),
  (643052048,⟨0,(0,0),[(0,2)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,1)],[]⟩),
  (1448358416,⟨0,(0,0),[(0,1)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,2),(1,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 605).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 605) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 605).kinds 0)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 605) positive 4 small 0 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 605).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 605) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass605S0
