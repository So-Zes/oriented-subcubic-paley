module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass605S29

open GateTable

def small : List ℕ := GateBits.wordBlock 24 18 0xc47e8bc47e5ab0633eb06249a6261895945d9593ca8d1c93811b376e7bbe6de54b6a192269cdec67ddcb67b8d865b3d465b0f165ab24

def bans : List PortPair := [(1,2),(2,3),(0,4),(3,4),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1951662592,⟨0,(0,0),[(0,2)],[]⟩),
  (1968439808,⟨0,(0,0),[(0,2)],[]⟩),
  (1179910656,⟨0,(0,0),[(0,6)],[]⟩),
  (1985217024,⟨1,(2,0),[],[]⟩),
  (1951674880,⟨0,(0,0),[(0,2)],[]⟩),
  (1968452096,⟨0,(0,0),[(0,2)],[]⟩),
  (1179922944,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨1,(2,0),[],[]⟩),
  (1951666192,⟨0,(0,0),[(0,1)],[]⟩),
  (1968443408,⟨0,(0,0),[(0,1)],[]⟩),
  (1985220624,⟨0,(0,0),[(0,1)],[]⟩),
  (1951674384,⟨0,(0,0),[(0,1)],[]⟩),
  (1968451600,⟨0,(0,0),[(0,1)],[]⟩),
  (1985228816,⟨0,(0,0),[(0,1)],[]⟩),
  (1096024592,⟨0,(0,0),[(0,1)],[]⟩),
  (1901330960,⟨0,(0,0),[(0,1)],[]⟩),
  (1951662608,⟨0,(0,0),[(0,1)],[]⟩),
  (1968439824,⟨0,(0,0),[(0,1)],[]⟩),
  (1179910672,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (1951666704,⟨0,(0,0),[(0,1)],[]⟩),
  (1968443920,⟨0,(0,0),[(0,1)],[]⟩),
  (1179914768,⟨0,(0,0),[(0,1)],[]⟩),
  (1985221136,⟨0,(0,0),[(0,1)],[]⟩),
  (374485520,⟨1,(1,2),[],[]⟩),
  (1985098256,⟨0,(0,0),[(1,7)],[]⟩),
  (371470864,⟨0,(0,0),[(2,4)],[]⟩),
  (1982083600,⟨0,(0,0),[(1,7)],[]⟩),
  (1096036880,⟨0,(0,0),[(0,1)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,1)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,1)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,1)],[]⟩),
  (374616592,⟨0,(0,0),[(2,4)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,1)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,1),(2,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 605).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 605) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 605).kinds 29)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 605) positive 4 small 29 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 605).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 605) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass605S29
