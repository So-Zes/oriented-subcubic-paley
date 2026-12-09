module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass364S111

open GateTable

def small : List ℕ := GateBits.wordBlock 28 60 0xbfa6f85bf3e829bf225f9bf18fe9bf0f9d9be8c4fcbe8c4eebe8c4e0be8c4c4be8c1debaae1bdba20c3bba20c15b990ac9b990a05b7fe195b37f201b36391eb35100eb2f1415b2c25c5b265186b265169b264ffeb1d9b42b1d9a7eb15bce6b1526d6b1490c6b1364a6b0c6745b02fae5b02fad7b02fac9b02faadb02fa05ac517d2ac517b4ab40292aaa96daaa1ae0eaa1aafea495d31a37b1e1a37b1d2a313479a25ffada25fe259cea39d9cd7c159cb23d59cb20019bc77ca9bbe4069bab8aa9bab7e69b56f159b31aa99b284999b2824d ++
      GateBits.wordBlock 28 30 0xc909f85c909dfdc88691dc87c0d5c8611a1c8001b5c7ed595c7d1365c7c7d55c764a4ec74881ec6e7d99c647fa5c647f7dc647c6dc5ba9fdc5ba9d3c5ba9c5c5ba9b7c5ba875c1dba81c1a3621c14db0dc14d8c1c0a5712c04714dc03dcc5c03660ebfa7049bfa703e

def bans : List PortPair := [(1,2),(1,3),(2,3),(1,4),(2,4),(1,5),(3,5),(4,5),(0,6),(2,6),(3,6),(0,7),(4,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985163776,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,4)],[]⟩),
  (1901277200,⟨0,(0,0),[(0,3)],[]⟩),
  (1968386064,⟨0,(0,0),[(0,3)],[]⟩),
  (1985163280,⟨0,(0,0),[(0,3)],[]⟩),
  (1901342736,⟨0,(0,0),[(0,3)],[]⟩),
  (1968451600,⟨0,(0,0),[(0,3)],[]⟩),
  (1985228816,⟨0,(0,0),[(0,3)],[]⟩),
  (1901068816,⟨0,(0,0),[(0,2)],[]⟩),
  (1968177680,⟨0,(0,0),[(0,2)],[]⟩),
  (1984954896,⟨1,(0,7),[],[]⟩),
  (1901330960,⟨0,(0,0),[(0,2)],[]⟩),
  (357827088,⟨0,(0,0),[(1,4)],[]⟩),
  (1968439824,⟨1,(0,5),[],[]⟩),
  (374604304,⟨0,(0,0),[(1,4)],[]⟩),
  (1985217040,⟨1,(0,7),[],[]⟩),
  (1901081104,⟨0,(0,0),[(0,2)],[]⟩),
  (1968189968,⟨0,(0,0),[(2,3)],[]⟩),
  (1984967184,⟨1,(0,7),[],[]⟩),
  (1901277712,⟨0,(0,0),[(2,3)],[]⟩),
  (1968386576,⟨0,(0,0),[(1,5)],[]⟩),
  (642986512,⟨0,(0,0),[(1,5)],[]⟩),
  (1985163792,⟨1,(0,6),[(1,5)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,1)],[]⟩),
  (1901343248,⟨1,(0,1),[],[]⟩),
  (357839376,⟨0,(0,0),[(1,4)],[]⟩),
  (626274832,⟨0,(0,0),[(2,4)],[]⟩),
  (1968452112,⟨1,(0,5),[],[]⟩),
  (374616592,⟨0,(0,0),[(1,4)],[]⟩),
  (643052048,⟨0,(0,0),[(2,4)],[]⟩),
  (911487504,⟨0,(0,0),[(1,5)],[]⟩),
  (1985229328,⟨1,(0,6),[(1,5)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 364).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 364) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 364).kinds 111)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 364) positive 4 small 111 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 364).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 364) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass364S111
