module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass508S13

open GateTable

def small : List ℕ := GateBits.wordBlock 24 51 0x96c01d96bfbb96aa49963e898f19138ef9ac8ef8e88df52d876814875c9787481a87472586c6e985226585210d852003851fee851f1b813c957fb6827fb6517fab987985797804bf77fa0677f9d577e4f676c57b76c17376c0ff76c0f176bfce72e00d70535e7052cb7048437032a06f95ae6f92fe6f90c06f90b96f904068a19b68a139689e8b6896e268964f68918668810e6880dd687f86

def bans : List PortPair := [(0,2),(1,2),(0,3),(1,3),(2,3),(1,4),(2,4),(4,5),(0,6),(5,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (844313088,⟨0,(0,0),[(0,2)],[]⟩),
  (1918054912,⟨0,(0,0),[(0,2)],[]⟩),
  (911421952,⟨0,(0,0),[(0,2)],[]⟩),
  (1985163776,⟨0,(0,0),[(0,2)],[]⟩),
  (844378624,⟨0,(0,0),[(0,2)],[]⟩),
  (1112814080,⟨0,(0,0),[(0,2)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,2)],[]⟩),
  (911487488,⟨0,(0,0),[(0,2)],[]⟩),
  (1179922944,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,2)],[]⟩),
  (827535888,⟨0,(0,0),[(0,1)],[]⟩),
  (1901277712,⟨0,(0,0),[(0,1)],[]⟩),
  (844313104,⟨0,(0,0),[(0,1)],[]⟩),
  (1918054928,⟨0,(0,0),[(0,1)],[]⟩),
  (911421968,⟨0,(0,0),[(0,6)],[]⟩),
  (1985163792,⟨0,(0,0),[(0,6)],[]⟩),
  (369373712,⟨0,(0,0),[(0,2)],[]⟩),
  (1174680080,⟨0,(0,0),[(0,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,2)],[]⟩),
  (1108619792,⟨0,(0,0),[(0,2)],[]⟩),
  (1913926160,⟨0,(0,0),[(0,2)],[]⟩),
  (1125397008,⟨0,(0,0),[(0,2)],[]⟩),
  (1930703376,⟨0,(0,0),[(0,2)],[]⟩),
  (1175728656,⟨0,(0,0),[(0,2)],[]⟩),
  (1981035024,⟨0,(0,0),[(0,2)],[]⟩),
  (371470864,⟨0,(0,0),[(1,4)],[]⟩),
  (1176777232,⟨0,(0,0),[(2,3)],[]⟩),
  (1982083600,⟨0,(0,0),[(2,3)],[]⟩),
  (372519440,⟨0,(0,0),[(1,4)],[]⟩),
  (1177825808,⟨0,(0,0),[(2,3)],[]⟩),
  (1983132176,⟨0,(0,0),[(2,3)],[]⟩),
  (827601424,⟨0,(0,0),[(0,1)],[]⟩),
  (1096036880,⟨0,(0,0),[(0,1)],[]⟩),
  (1364472336,⟨0,(0,0),[(0,2)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,2)],[]⟩),
  (844378640,⟨0,(0,0),[(0,1)],[]⟩),
  (1112814096,⟨0,(0,0),[(0,2)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,2)],[]⟩),
  (1129591312,⟨0,(0,0),[(0,2)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,2)],[]⟩),
  (1414803984,⟨0,(0,0),[(0,2)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,2)],[]⟩),
  (374616592,⟨0,(0,0),[(1,4)],[]⟩),
  (911487504,⟨0,(0,0),[(0,6)],[]⟩),
  (1179922960,⟨1,(4,5),[],[]⟩),
  (1448358416,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,2),(4,7)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 508).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 508) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 508).kinds 13)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 508) positive 4 small 13 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 508).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 508) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass508S13
