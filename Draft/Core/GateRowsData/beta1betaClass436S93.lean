module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass436S93

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0x96b7c6a5a9239963d3fa56c4e295af67e526075949804e525fb19497d3e525eed9497a2e525e29949759e3c0e368ee90463a079f8e81cf63a06db8e819e63a06178e816d63a05538e8046a37cf778cdc31a336f3f8740cce1b191586c62d61b17f0863a266148363813e00dfe44af7f8542dfc37937f0aa35fa05287e81319fa04647e81009fa03a07e80cf9fa02dc7e7e9c5e609db79825f1e608b477d5ba5dd496b76c55e5cb8ba372e2cfdcb8a7871ca901c1028a6f97f6daed4166b2745da83f2d

def bans : List PortPair := [(1,2),(1,3),(2,3),(1,4),(3,4),(0,5),(0,6),(2,6),(3,6),(5,6),(0,7),(4,7),(5,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985229312,⟨0,(0,0),[(2,3)],[]⟩),
  (911486992,⟨0,(0,0),[(0,3)],[]⟩),
  (1716793360,⟨0,(0,0),[(0,3)],[]⟩),
  (1985228816,⟨0,(0,0),[(0,3)],[]⟩),
  (643039760,⟨0,(0,0),[(0,2)],[]⟩),
  (1716781584,⟨0,(0,0),[(0,2)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,2)],[]⟩),
  (638857744,⟨0,(0,0),[(2,3)],[]⟩),
  (907293200,⟨0,(0,0),[(2,3)],[]⟩),
  (1712599568,⟨0,(0,0),[(2,3)],[]⟩),
  (1981035024,⟨0,(0,0),[(2,3)],[]⟩),
  (908341776,⟨0,(0,0),[(2,3)],[]⟩),
  (1713648144,⟨0,(0,0),[(2,3)],[]⟩),
  (1982083600,⟨0,(0,0),[(2,3)],[]⟩),
  (640954896,⟨0,(0,0),[(2,3)],[]⟩),
  (1714696720,⟨0,(0,0),[(2,3)],[]⟩),
  (1983132176,⟨0,(0,0),[(2,3)],[]⟩),
  (642003472,⟨0,(0,0),[(2,3)],[]⟩),
  (910438928,⟨0,(0,0),[(2,3)],[]⟩),
  (1715745296,⟨0,(0,0),[(2,3)],[]⟩),
  (1984180752,⟨0,(0,0),[(2,3)],[]⟩),
  (374616592,⟨1,(1,0),[],[]⟩),
  (643052048,⟨0,(0,0),[(1,2),(3,6)],[]⟩),
  (911487504,⟨0,(0,0),[(2,3)],[]⟩),
  (1716793872,⟨0,(0,0),[(2,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(1,2),(3,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 436).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 436) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 436).kinds 93)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 436) positive 4 small 93 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 436).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 436) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass436S93
