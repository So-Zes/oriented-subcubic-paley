module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass524S25

open GateTable

def small : List ℕ := GateBits.wordBlock 24 60 0x8e203c8e1d708dfab88df7f08dd5348dccbd8dafb086506c862ae886056485dfe085ba5c8594d8856f547fe7017e2cef7e1e6e7df8ea7de1e87dd3667dade27d8b517d885e7d62da7d3d5675e6ae75c12a759ba675762275509e752b1a7505966db1cf6d8c4b6d66c76d41436d1bbf6cf63b6cd0b7658e28658b4765858c6568a46565c365600865432065403f653a84651d9c651abb65150064f81864f53764ef7c64d29464cfb364c9f864ad1064aa2f64a474 ++
      GateBits.wordBlock 24 15 0x96bfec96a327969a68967aca9674e4964f609629dc960d1996045895ded492fbfa8f03f68e90c88e6b448e45c0

def bans : List PortPair := [(1,2),(0,3),(2,3),(1,4),(2,4),(1,5),(4,5),(0,6),(4,6),(5,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1918054912,⟨0,(0,0),[(0,2)],[]⟩),
  (1985163776,⟨0,(0,0),[(0,2)],[]⟩),
  (1916023296,⟨0,(0,0),[(0,2)],[]⟩),
  (1983132160,⟨0,(0,0),[(0,2)],[]⟩),
  (844378624,⟨0,(0,0),[(0,2)],[]⟩),
  (1918120448,⟨0,(0,0),[(0,2)],[]⟩),
  (1934897664,⟨0,(0,0),[(0,2)],[]⟩),
  (911487488,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,2)],[]⟩),
  (1901334544,⟨0,(0,0),[(0,1)],[]⟩),
  (1985220624,⟨0,(0,0),[(0,1)],[]⟩),
  (1901277200,⟨0,(0,0),[(0,1)],[]⟩),
  (1985163280,⟨0,(0,0),[(0,1)],[]⟩),
  (1899245584,⟨0,(0,0),[(0,1)],[]⟩),
  (1983131664,⟨0,(0,0),[(0,1)],[]⟩),
  (827600912,⟨0,(0,0),[(0,1)],[]⟩),
  (1901342736,⟨0,(0,0),[(0,1)],[]⟩),
  (1934897168,⟨0,(0,0),[(0,1)],[]⟩),
  (911486992,⟨0,(0,0),[(0,1)],[]⟩),
  (1985228816,⟨0,(0,0),[(0,1)],[]⟩),
  (1984958992,⟨0,(0,0),[(0,5)],[]⟩),
  (1979978256,⟨0,(0,0),[(0,4)],[]⟩),
  (1901335056,⟨0,(0,0),[(0,1)],[]⟩),
  (1918112272,⟨0,(0,0),[(0,1)],[]⟩),
  (1985221136,⟨0,(0,0),[(0,6)],[]⟩),
  (1982870032,⟨0,(0,0),[(0,3)],[]⟩),
  (1934635536,⟨0,(0,0),[(0,3)],[]⟩),
  (911225360,⟨0,(0,0),[(0,5)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,5)],[]⟩),
  (1979920912,⟨0,(0,0),[(0,3)],[]⟩),
  (1901277712,⟨0,(0,0),[(1,2)],[]⟩),
  (1918054928,⟨0,(0,0),[(1,2)],[]⟩),
  (1985163792,⟨0,(0,0),[(1,2)],[]⟩),
  (1929654800,⟨0,(0,0),[(0,3)],[]⟩),
  (906244624,⟨0,(0,0),[(0,4)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,4)],[]⟩),
  (1899246096,⟨0,(0,0),[(1,2)],[]⟩),
  (1916023312,⟨0,(0,0),[(1,2)],[]⟩),
  (1983132176,⟨0,(0,0),[(1,2)],[]⟩),
  (827601424,⟨0,(0,0),[(0,1)],[]⟩),
  (1096036880,⟨0,(0,0),[(1,4)],[]⟩),
  (1901343248,⟨1,(0,7),[],[]⟩),
  (844378640,⟨0,(0,0),[(0,1)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,2)],[]⟩),
  (1934897680,⟨0,(0,0),[(1,2)],[]⟩),
  (374616592,⟨0,(0,0),[(4,6)],[]⟩),
  (643052048,⟨0,(0,0),[(1,2)],[]⟩),
  (911487504,⟨0,(0,0),[(0,6)],[]⟩),
  (1179922960,⟨0,(0,0),[(1,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(1,2),(4,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 524).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 524) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 524).kinds 25)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 524) positive 4 small 25 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 524).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 524) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass524S25
