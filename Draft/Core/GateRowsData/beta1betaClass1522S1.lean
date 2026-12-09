module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass1522S1

open GateTable

def small : List ℕ := GateBits.wordBlock 24 60 0x8903d889028189012a88ffd388fe7c88fd2588fbce837b99837a428378eb83779483763d8374e683738f7c4d4e7c4aa77c28bb7b340b7b32b47b315d7b30067b2eaf7b2d587b2c017aa0ad7405c674046f7403187401c174006a73ff1373fdbc6c4ac46c496d6c48166c46bf6c45686c44116c42ba66c28566c12e66bfd766be8066bd2966bbd266ba7b65a93c65a7e565a68e65a53765a3e065a28965a132651c7f651b286519d165187a6517236515cc651475 ++
      GateBits.wordBlock 24 15 0x91d82391d6cc91d57591d41e91d2c791d17091d01990b9719030b3902b659027e48aa74e898c71898b36897ad3

def bans : List PortPair := [(0,2),(0,3),(2,3),(1,4),(0,5),(3,5),(4,5),(1,6),(1,7),(2,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1448227328,⟨0,(0,0),[(0,5)],[]⟩),
  (1985098240,⟨0,(0,0),[(0,5)],[]⟩),
  (1448292864,⟨0,(0,0),[(0,5)],[]⟩),
  (1985163776,⟨0,(0,0),[(0,5)],[]⟩),
  (1414803968,⟨0,(0,0),[(0,5)],[]⟩),
  (1951674880,⟨0,(0,0),[(0,5)],[]⟩),
  (1179922944,⟨0,(0,0),[(0,4)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,5)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,5)],[]⟩),
  (1984966928,⟨0,(0,0),[(0,5)],[]⟩),
  (1985163536,⟨0,(0,0),[(0,5)],[]⟩),
  (1951674640,⟨0,(0,0),[(0,5)],[]⟩),
  (1179922704,⟨0,(0,0),[(0,5)],[]⟩),
  (1985229072,⟨0,(0,0),[(0,5)],[]⟩),
  (1984958992,⟨0,(0,0),[(0,5)],[]⟩),
  (1985090064,⟨0,(0,0),[(0,5)],[]⟩),
  (1951666704,⟨0,(0,0),[(0,5)],[]⟩),
  (1179914768,⟨0,(0,0),[(0,5)],[]⟩),
  (1985221136,⟨0,(0,0),[(0,5)],[]⟩),
  (101724688,⟨0,(0,0),[(0,1)],[]⟩),
  (1980772880,⟨0,(0,0),[(0,1)],[]⟩),
  (105918992,⟨0,(0,0),[(0,1)],[]⟩),
  (1448096272,⟨0,(0,0),[(0,1)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,5)],[]⟩),
  (101855760,⟨0,(0,0),[(0,1)],[]⟩),
  (1980903952,⟨0,(0,0),[(0,1)],[]⟩),
  (106050064,⟨0,(0,0),[(0,5)],[]⟩),
  (1448227344,⟨0,(0,0),[(0,5)],[]⟩),
  (1985098256,⟨0,(0,0),[(0,5)],[]⟩),
  (101921296,⟨0,(0,0),[(0,1)],[]⟩),
  (1980969488,⟨0,(0,0),[(0,1)],[]⟩),
  (106115600,⟨0,(0,0),[(0,5)],[]⟩),
  (1448292880,⟨0,(0,0),[(0,5)],[]⟩),
  (1985163792,⟨0,(0,0),[(0,5)],[]⟩),
  (68432400,⟨0,(0,0),[(0,1)],[]⟩),
  (1947480592,⟨0,(0,0),[(0,1)],[]⟩),
  (101986832,⟨0,(0,0),[(0,1)],[]⟩),
  (1175728656,⟨0,(0,0),[(0,1)],[]⟩),
  (1981035024,⟨0,(0,0),[(0,1)],[]⟩),
  (1884566032,⟨0,(0,0),[(3,7)],[]⟩),
  (55849488,⟨0,(0,0),[(0,3)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,3)],[]⟩),
  (72626704,⟨0,(0,0),[(0,1)],[]⟩),
  (1414803984,⟨0,(0,0),[(0,1)],[]⟩),
  (1951674896,⟨0,(0,0),[(0,5)],[]⟩),
  (1968452112,⟨0,(0,0),[(0,5)],[]⟩),
  (106181136,⟨1,(6,1),[],[]⟩),
  (1179922960,⟨0,(0,0),[(0,5)],[]⟩),
  (1448358416,⟨0,(0,0),[(0,5)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,5),(3,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 1522).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 1522) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 1522).kinds 1)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 1522) positive 4 small 1 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 1522).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 1522) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass1522S1
