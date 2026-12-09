module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass364S53

open GateTable

def small : List ℕ := GateBits.wordBlock 28 21 0x9583301936298a936295d8cc0ce18c16c228c16c13868f36a868f35b868f33d868f33b7ed38867dc5c177dc5bf979254a2792549379254927925475727053e727053a727052f7270511

def bans : List PortPair := [(1,2),(1,3),(2,3),(1,4),(2,4),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(0,7),(4,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1901342736,⟨0,(0,0),[(1,7)],[]⟩),
  (374616080,⟨0,(0,0),[(1,6)],[]⟩),
  (1985228816,⟨0,(0,0),[(4,5)],[]⟩),
  (1982018064,⟨0,(0,0),[(1,3)],[]⟩),
  (626209296,⟨0,(0,0),[(1,3)],[]⟩),
  (1968386576,⟨0,(0,0),[(1,3)],[]⟩),
  (642986512,⟨0,(0,0),[(1,3)],[]⟩),
  (1985163792,⟨0,(0,0),[(1,3)],[]⟩),
  (1982083600,⟨0,(0,0),[(1,3)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,2)],[]⟩),
  (626274832,⟨0,(0,0),[(1,3)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,3)],[]⟩),
  (374616592,⟨0,(0,0),[(0,2)],[]⟩),
  (643052048,⟨0,(0,0),[(1,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,2),(1,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 364).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 364) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 364).kinds 53)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 364) positive 4 small 53 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 364).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 364) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass364S53
