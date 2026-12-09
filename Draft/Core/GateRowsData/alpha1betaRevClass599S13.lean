module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass599S13

open GateTable

def small : List ℕ := GateBits.wordBlock 24 51 0xc6d884c6d7c0c6b54cc68f97c6442dc4825fc45caac41140c401f0c0b359c01c85bff6d0bfe71eb62328b5fd73b5b209b5a567b4870fb410f6b410c5b3f03bb3ca86b06c9fb02135af8a61af7d2ca95633a9561ea33dc09f14289df7c09df75e9dca949da4df9d59759595b494fee094d92b94d18393ae319362c792cbf392c41a8ea9fa8ea9ec846f6b825a9f7c3fe97a25887a258173fdf3

def bans : List PortPair := [(1,2),(0,3),(1,3),(0,4),(3,4),(1,5),(3,5),(4,5),(0,6),(2,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (374616080,⟨0,(0,0),[(0,3)],[]⟩),
  (1448357904,⟨0,(0,0),[(0,3)],[]⟩),
  (1985228816,⟨0,(0,0),[(0,3)],[]⟩),
  (374612496,⟨0,(0,0),[(2,4)],[]⟩),
  (1448354320,⟨0,(0,0),[(1,5)],[]⟩),
  (1985225232,⟨0,(0,0),[(1,7)],[]⟩),
  (318845456,⟨0,(0,0),[(0,3)],[]⟩),
  (1929458192,⟨0,(0,0),[(0,3)],[]⟩),
  (369177104,⟨0,(0,0),[(0,3)],[]⟩),
  (1979789840,⟨0,(0,0),[(0,3)],[]⟩),
  (324088336,⟨0,(0,0),[(0,3)],[]⟩),
  (1934701072,⟨0,(0,0),[(0,3)],[]⟩),
  (357642768,⟨0,(0,0),[(0,3)],[]⟩),
  (1968255504,⟨0,(0,0),[(0,3)],[]⟩),
  (374419984,⟨0,(0,0),[(0,6)],[]⟩),
  (1985032720,⟨0,(0,0),[(0,6)],[]⟩),
  (374485520,⟨0,(0,0),[(2,3)],[]⟩),
  (1448227344,⟨0,(0,0),[(1,5)],[]⟩),
  (1985098256,⟨0,(0,0),[(1,7)],[]⟩),
  (319042064,⟨0,(0,0),[(0,3)],[]⟩),
  (1124348432,⟨0,(0,0),[(0,3)],[]⟩),
  (1929654800,⟨0,(0,0),[(0,3)],[]⟩),
  (369373712,⟨0,(0,0),[(0,3)],[]⟩),
  (1174680080,⟨0,(0,0),[(0,3)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,3)],[]⟩),
  (321139216,⟨0,(0,0),[(0,3)],[]⟩),
  (1931751952,⟨0,(0,0),[(0,3)],[]⟩),
  (337916432,⟨0,(0,0),[(0,3)],[]⟩),
  (1948529168,⟨0,(0,0),[(0,3)],[]⟩),
  (371470864,⟨0,(0,0),[(0,3)],[]⟩),
  (1982083600,⟨0,(0,0),[(0,3)],[]⟩),
  (559165968,⟨0,(0,0),[(0,3)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,3)],[]⟩),
  (324284944,⟨0,(0,0),[(0,3)],[]⟩),
  (1129591312,⟨0,(0,0),[(0,3)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,3)],[]⟩),
  (341062160,⟨0,(0,0),[(0,3)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,3)],[]⟩),
  (357839376,⟨0,(0,0),[(0,3)],[]⟩),
  (626274832,⟨0,(0,0),[(0,3)],[]⟩),
  (1163145744,⟨0,(0,0),[(0,3)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,3)],[]⟩),
  (374616592,⟨1,(1,2),[],[]⟩),
  (643052048,⟨0,(0,0),[(0,3)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,6)],[]⟩),
  (1448358416,⟨0,(0,0),[(1,5)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,3),(1,7)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 599).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 599) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 599).kinds 13)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 599) positive 4 small 13 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 599).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 599) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass599S13
