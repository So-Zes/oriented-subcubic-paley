module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass607S59

open GateTable

def small : List ℕ := GateBits.wordBlock 26 33 0x311bdffc46f67711b562bbb017aeebf9abbabc92d84bdfb5fe15ad7f855b5fe11ad7f841b5fe0fed3de8cadc364ab70d61adbfcde9a5482a6882fe9a20bea6882c69a20ada6882a69813cca0572c27bdc1e9ecd3ce7b34e59ecd38a7b34db9ecd3665c59e09715a8a5c5176

def bans : List PortPair := [(0,2),(1,2),(1,3),(0,4),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(3,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985225216,⟨0,(0,0),[(0,2)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,2)],[]⟩),
  (1918108176,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (369369616,⟨0,(0,0),[(0,4)],[]⟩),
  (637805072,⟨0,(0,0),[(0,4)],[]⟩),
  (1979982352,⟨0,(0,0),[(0,4)],[]⟩),
  (374612496,⟨0,(0,0),[(0,4)],[]⟩),
  (643047952,⟨0,(0,0),[(0,4)],[]⟩),
  (1985225232,⟨0,(0,0),[(1,2)],[]⟩),
  (302264848,⟨0,(0,0),[(0,4)],[]⟩),
  (839135760,⟨0,(0,0),[(0,4)],[]⟩),
  (1912877584,⟨0,(0,0),[(0,4)],[]⟩),
  (1946432016,⟨0,(0,0),[(0,4)],[]⟩),
  (369373712,⟨0,(0,0),[(0,4)],[]⟩),
  (637809168,⟨0,(0,0),[(0,4)],[]⟩),
  (906244624,⟨0,(0,0),[(0,4)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,4)],[]⟩),
  (307507728,⟨0,(0,0),[(0,4)],[]⟩),
  (844378640,⟨0,(0,0),[(0,4)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,2)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,4)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,4)],[]⟩),
  (374616592,⟨0,(0,0),[(0,4)],[]⟩),
  (643052048,⟨0,(0,0),[(0,4)],[]⟩),
  (911487504,⟨0,(0,0),[(0,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,6),(1,2)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 607).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 607) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 607).kinds 59)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 607) positive 4 small 59 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 607).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 607) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass607S59
