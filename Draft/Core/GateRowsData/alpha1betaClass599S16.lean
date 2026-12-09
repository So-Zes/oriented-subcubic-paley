module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1beta gate -/

namespace Seven.GateCore.alpha1betaClass599S16

open GateTable

def small : List ℕ := GateBits.wordBlock 23 51 0x181e5cef6ead5e91f0bcd877798aa6d5ec05a7216b498c36920ae878f8d05b1da01f674017c26fd2e4ac22a9456ad277fb24ef19c5c40f8b881cf9d63df27ed3e2f507c5e3ef6e419bb5d4aff3525f9b3abcdb25799002de3655b7b60b49b7169260a2e2b645c5667eb248fb0941f3b733e31fe7c60ecc507c18a0f62eb4385c3ac8b747e96bc332d77a23147e4522458629a8

def bans : List PortPair := [(1,2),(0,3),(2,3),(0,4),(3,4),(2,5),(3,5),(4,5),(0,6),(0,7),(1,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1918120448,⟨0,(0,0),[(0,3)],[]⟩),
  (1968452096,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,3)],[]⟩),
  (1918112272,⟨0,(0,0),[(1,4)],[]⟩),
  (1968443920,⟨0,(0,0),[(1,4)],[]⟩),
  (1985221136,⟨0,(0,0),[(1,4)],[]⟩),
  (1917923856,⟨0,(0,0),[(1,3)],[]⟩),
  (1968255504,⟨0,(0,0),[(1,3)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,3)],[]⟩),
  (839004688,⟨0,(0,0),[(0,3)],[]⟩),
  (1912746512,⟨0,(0,0),[(0,3)],[]⟩),
  (906113552,⟨0,(0,0),[(0,3)],[]⟩),
  (1979855376,⟨0,(0,0),[(0,3)],[]⟩),
  (844247568,⟨0,(0,0),[(0,3)],[]⟩),
  (1381118480,⟨0,(0,0),[(0,3)],[]⟩),
  (1917989392,⟨0,(0,0),[(0,7)],[]⟩),
  (911356432,⟨0,(0,0),[(0,3)],[]⟩),
  (1448227344,⟨0,(0,0),[(0,3)],[]⟩),
  (1985098256,⟨0,(0,0),[(0,7)],[]⟩),
  (839135760,⟨0,(0,0),[(0,3)],[]⟩),
  (1912877584,⟨0,(0,0),[(0,3)],[]⟩),
  (872690192,⟨0,(0,0),[(0,3)],[]⟩),
  (1946432016,⟨0,(0,0),[(0,3)],[]⟩),
  (906244624,⟨0,(0,0),[(0,3)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,3)],[]⟩),
  (840184336,⟨0,(0,0),[(0,3)],[]⟩),
  (1108619792,⟨0,(0,0),[(0,3)],[]⟩),
  (1913926160,⟨0,(0,0),[(0,3)],[]⟩),
  (907293200,⟨0,(0,0),[(0,3)],[]⟩),
  (1175728656,⟨0,(0,0),[(0,3)],[]⟩),
  (1981035024,⟨0,(0,0),[(0,3)],[]⟩),
  (559165968,⟨0,(0,0),[(0,3)],[]⟩),
  (1364472336,⟨0,(0,0),[(0,3)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,3)],[]⟩),
  (844378640,⟨0,(0,0),[(0,3)],[]⟩),
  (1112814096,⟨0,(0,0),[(0,3)],[]⟩),
  (1381249552,⟨0,(0,0),[(0,3)],[]⟩),
  (1918120464,⟨1,(1,2),[],[]⟩),
  (877933072,⟨0,(0,0),[(0,3)],[]⟩),
  (1414803984,⟨0,(0,0),[(0,3)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,7)],[]⟩),
  (1968452112,⟨0,(0,0),[(1,3)],[]⟩),
  (643052048,⟨0,(0,0),[(0,3)],[]⟩),
  (911487504,⟨0,(0,0),[(0,3)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,3)],[]⟩),
  (1448358416,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,3),(2,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 1 599).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 1 599) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 1 599).kinds 16)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 1 599) positive 4 small 16 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 1 599).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 1 599) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaClass599S16
