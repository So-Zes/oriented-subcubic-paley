module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass1498S5

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0x93ea0024d7294935ca4a4d22478f24136393ec98d2af0e32eeef8c2e6be3040ee8c103ae204dfd878e27e1c38d5870ce361a282386878be18210b8582f96140193850027a13fead84e20060139337ff329dfb39a17e5f335f6f6fe7dbdbf5f6cef079a2181e48022791eca1e27b64781b8b1de638377983d1dc4e5276a39f1da4684768fca5da3e03726b025c9a98c71eb1bdc59c8270e0791c184c76fdde3dbf6f8e6f613c9bd6a576f57585bd5cce6b3cbe1ab0e006a55241a743df693c575a2b67b ++
      GateBits.wordBlock 26 3 0x255f7da94e69165164d4

def bans : List PortPair := [(0,2),(0,3),(1,3),(2,3),(0,4),(2,4),(0,5),(1,5),(3,5),(4,5),(1,6),(1,7),(2,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1448292864,⟨0,(0,0),[(0,5)],[]⟩),
  (1985163776,⟨0,(0,0),[(0,5)],[]⟩),
  (1982083584,⟨0,(0,0),[(0,7)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,5)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,7)],[]⟩),
  (911487248,⟨0,(0,0),[(1,3)],[]⟩),
  (1448358160,⟨0,(0,0),[(1,3)],[]⟩),
  (1985229072,⟨0,(0,0),[(1,3)],[]⟩),
  (908145168,⟨0,(0,0),[(0,2)],[]⟩),
  (1981886992,⟨0,(0,0),[(0,2)],[]⟩),
  (810627600,⟨0,(0,0),[(0,5)],[]⟩),
  (1884369424,⟨0,(0,0),[(0,5)],[]⟩),
  (894513680,⟨0,(0,0),[(0,5)],[]⟩),
  (1968255504,⟨0,(0,0),[(0,5)],[]⟩),
  (911290896,⟨0,(0,0),[(1,3)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,3)],[]⟩),
  (1881354768,⟨0,(0,0),[(0,2)],[]⟩),
  (1914909200,⟨0,(0,0),[(0,2)],[]⟩),
  (1982018064,⟨0,(0,0),[(0,2)],[]⟩),
  (1884500496,⟨0,(0,0),[(0,5)],[]⟩),
  (1918054928,⟨0,(0,0),[(0,2)],[]⟩),
  (1968386576,⟨0,(0,0),[(0,5)],[]⟩),
  (106115600,⟨0,(0,0),[(0,1)],[]⟩),
  (1448292880,⟨0,(0,0),[(0,1)],[]⟩),
  (1985163792,⟨1,(6,1),[],[]⟩),
  (807678480,⟨0,(0,0),[(0,2)],[]⟩),
  (1881420304,⟨0,(0,0),[(0,2)],[]⟩),
  (841232912,⟨0,(0,0),[(0,2)],[]⟩),
  (1914974736,⟨0,(0,0),[(0,2)],[]⟩),
  (103035408,⟨0,(0,0),[(0,1)],[]⟩),
  (908341776,⟨1,(6,1),[],[]⟩),
  (1982083600,⟨2,(0,6),[(2,3)],[(1,7)]⟩),
  (810824208,⟨0,(0,0),[(0,5)],[]⟩),
  (1884566032,⟨0,(0,0),[(0,5)],[]⟩),
  (844378640,⟨0,(0,0),[(0,2)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,2)],[]⟩),
  (894710288,⟨0,(0,0),[(0,5)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,5)],[]⟩),
  (106181136,⟨0,(0,0),[(0,1)],[]⟩),
  (911487504,⟨1,(6,1),[],[]⟩),
  (1448358416,⟨0,(0,0),[(1,5)],[]⟩),
  (1985229328,⟨0,(0,0),[(1,7),(2,5)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 1498).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 1498) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 1498).kinds 5)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 1498) positive 4 small 5 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 1498).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 1498) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass1498S5
