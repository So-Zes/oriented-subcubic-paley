module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass583S16

open GateTable

def small : List ℕ := GateBits.wordBlock 22 60 0x906f522ecce88c69e1e63284ac9e0df96807355fd8fa7b4979dcbc2731499c075b6c02fd9fa2363ce1d8cdd35fb3ad6e64f577ecd4b0a1522bfd3af994e118d27dc745dcad0963f41c23cf69f3398d5cdf2e83567fcc53632d331cadd0e2918ac93f8f233f74838f31cc95c70b441b965869a3a1812a05defa164e784fe0c13617848d020fddc03d1c20e19982f0d40b2c9827fca07a8e01c48a05e4b80e39c02f7b807292 ++
      GateBits.wordBlock 22 15 0x31e586c6687b0deeabf613aed1b2b72c5acc47aaef77aa437ca6b80e93ce0a0d91272fa898a43252270

def bans : List PortPair := [(0,2),(1,3),(2,3),(1,4),(1,5),(3,5),(4,5),(0,6),(0,7),(1,7),(4,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985098240,⟨0,(0,0),[(0,2)],[]⟩),
  (1982083584,⟨0,(0,0),[(0,4)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,4)],[]⟩),
  (643052032,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,4)],[]⟩),
  (1448345872,⟨0,(0,0),[(0,5)],[]⟩),
  (1985216784,⟨0,(0,0),[(0,5)],[]⟩),
  (1984966928,⟨0,(0,0),[(0,1)],[]⟩),
  (906244368,⟨0,(0,0),[(0,3)],[]⟩),
  (1979986192,⟨0,(0,0),[(0,3)],[]⟩),
  (911487248,⟨0,(0,0),[(1,4)],[]⟩),
  (1448358160,⟨0,(0,0),[(1,4)],[]⟩),
  (1985229072,⟨0,(0,0),[(1,4)],[]⟩),
  (1448215056,⟨0,(0,0),[(0,5)],[]⟩),
  (1985085968,⟨0,(0,0),[(0,5)],[]⟩),
  (639894032,⟨0,(0,0),[(0,2)],[]⟩),
  (1982071312,⟨0,(0,0),[(0,2)],[]⟩),
  (1381237264,⟨0,(0,0),[(0,5)],[]⟩),
  (1918108176,⟨0,(0,0),[(0,5)],[]⟩),
  (643039760,⟨0,(0,0),[(0,2)],[]⟩),
  (1448346128,⟨0,(0,0),[(0,5)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,5)],[]⟩),
  (1981821456,⟨0,(0,0),[(0,1)],[]⟩),
  (1917858320,⟨0,(0,0),[(0,1)],[]⟩),
  (642789904,⟨0,(0,0),[(0,1)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,1)],[]⟩),
  (906113552,⟨0,(0,0),[(0,3)],[]⟩),
  (1979855376,⟨0,(0,0),[(0,3)],[]⟩),
  (911356432,⟨0,(0,0),[(1,2)],[]⟩),
  (1448227344,⟨0,(0,0),[(1,2)],[]⟩),
  (1985098256,⟨0,(0,0),[(1,2)],[]⟩),
  (839135760,⟨0,(0,0),[(0,3)],[]⟩),
  (1912877584,⟨0,(0,0),[(0,3)],[]⟩),
  (637809168,⟨0,(0,0),[(0,2)],[]⟩),
  (906244624,⟨0,(0,0),[(0,3)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,3)],[]⟩),
  (639906320,⟨0,(0,0),[(0,2)],[]⟩),
  (908341776,⟨0,(0,0),[(0,2)],[]⟩),
  (1982083600,⟨0,(0,0),[(0,7)],[]⟩),
  (1364472336,⟨0,(0,0),[(1,5)],[]⟩),
  (1901343248,⟨0,(0,0),[(1,5)],[]⟩),
  (844378640,⟨0,(0,0),[(0,3)],[]⟩),
  (1381249552,⟨0,(0,0),[(0,3)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,7)],[]⟩),
  (1934897680,⟨0,(0,0),[(1,4)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,7)],[]⟩),
  (643052048,⟨0,(0,0),[(1,4)],[]⟩),
  (911487504,⟨0,(0,0),[(1,4)],[]⟩),
  (1448358416,⟨1,(6,0),[],[]⟩),
  (1985229328,⟨0,(0,0),[(1,4),(5,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 583).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 583) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 583).kinds 16)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 583) positive 4 small 16 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 583).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 583) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass583S16
