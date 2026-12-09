module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass607S27

open GateTable

def small : List ℕ := GateBits.wordBlock 26 51 0x315d6afc575a1711bd0ac46f056f6f2e4bdbcb06eebe74bbaf786d8072db5fdf5ad7f730b5fdcbed7f71bb5fdc66d3dd66b47d47ed15f0fae4624eb9187eadc31b2b70b46a7b3ff29e84f4a68a0d69a2071a6880b29a202ba68807a9a201aa604ce6815bbb9f632127d67009ed055a7b34139eccfc27b33ed9eccf9a7b33e49a29d26689f3f99a69066697939923426648a5b989f60e627827981c9a6606a5f9798c4e5e5db7

def bans : List PortPair := [(0,2),(1,2),(1,3),(0,4),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(3,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (643052032,⟨0,(0,0),[(0,3)],[]⟩),
  (1179922944,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,3)],[]⟩),
  (643039760,⟨0,(0,0),[(0,1)],[]⟩),
  (1179910672,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (1979982352,⟨0,(0,0),[(1,2)],[]⟩),
  (1951670800,⟨0,(0,0),[(0,4)],[]⟩),
  (1968448016,⟨0,(0,0),[(1,2)],[]⟩),
  (374612496,⟨0,(0,0),[(0,4)],[]⟩),
  (643047952,⟨0,(0,0),[(0,4)],[]⟩),
  (1985225232,⟨0,(0,0),[(0,4),(1,2)],[]⟩),
  (1912877584,⟨0,(0,0),[(1,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(1,3)],[]⟩),
  (307507728,⟨0,(0,0),[(0,4)],[]⟩),
  (844378640,⟨0,(0,0),[(0,4)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,2)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,4)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,3)],[]⟩),
  (374616592,⟨0,(0,0),[(0,4)],[]⟩),
  (643052048,⟨0,(0,0),[(1,3)],[]⟩),
  (911487504,⟨0,(0,0),[(0,4)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,1)],[]⟩),
  (1448358416,⟨0,(0,0),[(0,6)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,4),(1,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 607).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 607) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 607).kinds 27)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 607) positive 4 small 27 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 607).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 607) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass607S27
