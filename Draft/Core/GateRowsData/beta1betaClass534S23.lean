module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass534S23

open GateTable

def small : List ℕ := GateBits.wordBlock 24 18 0xc8b168c8933ac88da6c70640c65e96c16497c10f7bc0e769c0dc10bf9097b9a632b28a1cb277eeb1cd29b17ba7b178ddaa05cba27742

def bans : List PortPair := [(0,2),(1,2),(1,3),(3,4),(1,5),(2,5),(4,5),(0,6),(4,6),(5,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1896088080,⟨0,(0,0),[(0,4)],[]⟩),
  (1912865296,⟨0,(0,0),[(0,4)],[]⟩),
  (637796880,⟨0,(0,0),[(0,6)],[]⟩),
  (1979974160,⟨1,(4,0),[],[]⟩),
  (1901330960,⟨0,(0,0),[(0,4)],[]⟩),
  (1918108176,⟨0,(0,0),[(0,4)],[]⟩),
  (643039760,⟨0,(0,0),[(0,5)],[]⟩),
  (1985217040,⟨1,(4,0),[],[]⟩),
  (1898983952,⟨0,(0,0),[(0,3)],[]⟩),
  (1915761168,⟨0,(0,0),[(0,3)],[]⟩),
  (1982870032,⟨0,(0,0),[(0,3)],[]⟩),
  (1901081104,⟨0,(0,0),[(0,3)],[]⟩),
  (1917858320,⟨0,(0,0),[(0,3)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,3)],[]⟩),
  (911290896,⟨0,(0,0),[(1,2)],[]⟩),
  (1985032720,⟨0,(0,0),[(1,2)],[]⟩),
  (911356432,⟨1,(3,2),[],[]⟩),
  (1985098256,⟨0,(0,0),[(3,7)],[]⟩),
  (1896100368,⟨0,(0,0),[(0,3)],[]⟩),
  (1912877584,⟨0,(0,0),[(0,3)],[]⟩),
  (587477520,⟨0,(0,0),[(0,3)],[]⟩),
  (1929654800,⟨0,(0,0),[(0,3)],[]⟩),
  (637809168,⟨0,(0,0),[(0,3)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,3)],[]⟩),
  (1899246096,⟨0,(0,0),[(0,3)],[]⟩),
  (1916023312,⟨0,(0,0),[(0,3)],[]⟩),
  (640954896,⟨0,(0,0),[(0,3)],[]⟩),
  (1983132176,⟨0,(0,0),[(0,3)],[]⟩),
  (1901343248,⟨0,(0,0),[(0,3)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,3)],[]⟩),
  (592720400,⟨0,(0,0),[(0,3)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,3)],[]⟩),
  (643052048,⟨0,(0,0),[(0,3)],[]⟩),
  (911487504,⟨0,(0,0),[(2,4)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,3),(2,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 534).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 534) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 534).kinds 23)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 534) positive 4 small 23 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 534).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 534) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass534S23
