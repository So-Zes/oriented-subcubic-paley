module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass5134S1

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0x91bebd64330f790c991a42b8e1904909a4124259049092412423904908a412421904908240d3e29033a8a2a421b8a8683e2a176f899e076266d6c897fc4225ff0f897fc3a25ff0d897fc3225ff0b897fc2a246b1282518c20945fb825173e07b20581d8342075b907c33f29f0cfc97c33f21f0cfc77c33f19f0cfc57c33f11f0a8547c296d1ec8cee7abe55deaa7ef7aa8abdd416ba74fb871d3eb7c738ff91ce3f53738fc7db75e096dd7699b75d476ce4d25b388986cc6b359aa5286598acd94cd91

def bans : List PortPair := [(0,2),(0,3),(2,3),(0,4),(3,4),(1,5),(2,5),(1,6),(3,6),(4,6),(1,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985229312,⟨0,(0,0),[(3,4)],[]⟩),
  (1984172560,⟨0,(0,0),[(1,4)],[]⟩),
  (1968443920,⟨0,(0,0),[(1,4)],[]⟩),
  (1985221136,⟨0,(0,0),[(1,4)],[]⟩),
  (1982935568,⟨0,(0,0),[(1,3)],[]⟩),
  (1968255504,⟨0,(0,0),[(1,3)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,3)],[]⟩),
  (1979986448,⟨1,(1,0),[],[]⟩),
  (104083984,⟨0,(0,0),[(3,4)],[]⟩),
  (640954896,⟨0,(0,0),[(3,4)],[]⟩),
  (1177825808,⟨0,(0,0),[(3,4)],[]⟩),
  (1983132176,⟨0,(0,0),[(3,4)],[]⟩),
  (105132560,⟨0,(0,0),[(3,4)],[]⟩),
  (642003472,⟨0,(0,0),[(3,4)],[]⟩),
  (910438928,⟨0,(0,0),[(3,4)],[]⟩),
  (1984180752,⟨0,(0,0),[(0,4),(3,6)],[]⟩),
  (89403920,⟨0,(0,0),[(3,4)],[]⟩),
  (626274832,⟨0,(0,0),[(3,4)],[]⟩),
  (894710288,⟨0,(0,0),[(3,4)],[]⟩),
  (1163145744,⟨0,(0,0),[(3,4)],[]⟩),
  (1968452112,⟨0,(0,0),[(3,4)],[]⟩),
  (106181136,⟨0,(0,0),[(3,4)],[]⟩),
  (643052048,⟨0,(0,0),[(3,4)],[]⟩),
  (911487504,⟨0,(0,0),[(3,4)],[]⟩),
  (1179922960,⟨0,(0,0),[(3,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,4),(3,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 5134).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 5134) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 5134).kinds 1)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 5134) positive 4 small 1 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 5134).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 5134) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass5134S1
