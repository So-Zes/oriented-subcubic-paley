module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass364S180

open GateTable

def small : List ℕ := GateBits.wordBlock 26 9 0x236911f86108413829d54a40944d5af7133879745e5f8313044e0451f80

def bans : List PortPair := [(1,2),(1,3),(2,3),(1,4),(2,4),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(0,7),(4,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985163776,⟨0,(0,0),[(3,5)],[]⟩),
  (911487488,⟨0,(0,0),[(3,4)],[]⟩),
  (1985229312,⟨0,(0,0),[(3,4)],[]⟩),
  (1984954896,⟨0,(0,0),[(0,5)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,4)],[]⟩),
  (911225360,⟨0,(0,0),[(0,3)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,3)],[]⟩),
  (1979920912,⟨0,(0,0),[(0,3)],[]⟩),
  (1982018064,⟨0,(0,0),[(1,3)],[]⟩),
  (1968386576,⟨0,(0,0),[(1,3)],[]⟩),
  (1985163792,⟨0,(0,0),[(0,1),(2,6)],[]⟩),
  (906244624,⟨0,(0,0),[(0,3)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,3)],[]⟩),
  (1982083600,⟨0,(0,0),[(1,3)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,3)],[]⟩),
  (911487504,⟨0,(0,0),[(3,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(3,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 364).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 364) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 364).kinds 180)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 364) positive 4 small 180 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 364).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 364) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass364S180
