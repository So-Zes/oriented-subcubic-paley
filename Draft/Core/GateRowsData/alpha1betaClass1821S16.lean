module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass1821S16

open GateTable

def small : List ℕ := GateBits.wordBlock 24 60 0xb7982ab58596b37892b17330af6380af637faf637eaf637daf637caf637baf637aaef8409cc6c798a9489696b494b9fd9489e29489e19489e09489df9489de9489dd9489dc92844e7fe2d07e25f57dd8467dd8187dd7e575cb1b759afb63046960f3ee5f37135ee9685ee9675ee9665ee9655ee9645ee9635ee9625accdb58cd09464b67462dd8462da4462d1242a12c4205ce3ffb78273ec223b27b232a432329ae23294b215aa6210cf7084fad043a9c023010

def bans : List PortPair := [(1,3),(2,3),(1,4),(2,4),(3,4),(0,5),(2,5),(0,6),(1,6),(3,6),(0,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1983132160,⟨0,(0,0),[(0,3)],[]⟩),
  (1968452096,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,3)],[]⟩),
  (1981022736,⟨0,(0,0),[(0,1)],[]⟩),
  (1968439824,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (1984967184,⟨0,(0,0),[(1,3)],[]⟩),
  (638857744,⟨0,(0,0),[(1,3)],[]⟩),
  (907293200,⟨0,(0,0),[(1,3)],[]⟩),
  (1175728656,⟨0,(0,0),[(1,3)],[]⟩),
  (1981035024,⟨0,(0,0),[(1,3),(6,7)],[]⟩),
  (372519440,⟨0,(0,0),[(1,3)],[]⟩),
  (640954896,⟨0,(0,0),[(1,3)],[]⟩),
  (1177825808,⟨0,(0,0),[(1,3)],[]⟩),
  (1983132176,⟨0,(0,0),[(1,3)],[]⟩),
  (1984180752,⟨1,(0,4),[],[]⟩),
  (357839376,⟨0,(0,0),[(1,3)],[]⟩),
  (626274832,⟨0,(0,0),[(1,3)],[]⟩),
  (894710288,⟨0,(0,0),[(1,3)],[]⟩),
  (1163145744,⟨0,(0,0),[(1,3)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,3)],[]⟩),
  (374616592,⟨0,(0,0),[(1,3)],[]⟩),
  (643052048,⟨0,(0,0),[(1,3)],[]⟩),
  (911487504,⟨0,(0,0),[(1,3)],[]⟩),
  (1179922960,⟨0,(0,0),[(1,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(1,4),(3,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 1821).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 1821) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 1821).kinds 16)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 1821) positive 4 small 16 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 1821).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 1821) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass1821S16
