module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass1821S47

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0xc88329f21d1adc800c9f2002bec8008771f7a0fc6fb6ab0330eec044fa3008b39bf3fd82fcfed4bf3fa3afce111ba97d8ee85f91b910c6ee44314b910c36e44306b910bfee442f8b910bc6e3f55fb88e22ae02803b35fb06cd6144b155266c5545ab1550fac50689b0d26d2b0a836aba8ab6aea2a6aba8a7eaea298aba8a46aea28aaba8a0eae7275ab25742aa833ca99970e943432a4f245693c90ea4f241e93c900a4f23e693c8f2a4f23ae91b960a3ecfb28da6faa2e519a76e4ec9d3695270c555

def bans : List PortPair := [(1,3),(2,3),(1,4),(2,4),(3,4),(0,5),(2,5),(0,6),(5,6),(0,7),(1,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1983132160,⟨0,(0,0),[(0,3)],[]⟩),
  (1448358400,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,3)],[]⟩),
  (1981022736,⟨0,(0,0),[(0,1)],[]⟩),
  (1448346128,⟨0,(0,0),[(0,1)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,1)],[]⟩),
  (1984967184,⟨0,(0,0),[(1,3)],[]⟩),
  (1913926160,⟨0,(0,0),[(1,3)],[]⟩),
  (1930703376,⟨0,(0,0),[(1,3)],[]⟩),
  (1947480592,⟨0,(0,0),[(1,3)],[]⟩),
  (1981035024,⟨0,(0,0),[(1,3),(6,7)],[]⟩),
  (1899246096,⟨0,(0,0),[(1,3)],[]⟩),
  (1916023312,⟨0,(0,0),[(1,3)],[]⟩),
  (1949577744,⟨0,(0,0),[(1,3)],[]⟩),
  (1983132176,⟨0,(0,0),[(1,3)],[]⟩),
  (1984180752,⟨1,(4,0),[],[]⟩),
  (1364472336,⟨0,(0,0),[(1,3)],[]⟩),
  (1901343248,⟨0,(0,0),[(1,3)],[]⟩),
  (1381249552,⟨0,(0,0),[(1,3)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,3)],[]⟩),
  (1398026768,⟨0,(0,0),[(1,3)],[]⟩),
  (1934897680,⟨0,(0,0),[(1,3)],[]⟩),
  (1414803984,⟨0,(0,0),[(1,3)],[]⟩),
  (1951674896,⟨0,(0,0),[(1,3)],[]⟩),
  (1448358416,⟨0,(0,0),[(1,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(1,4),(3,7)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 1821).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 1821) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 1821).kinds 47)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 1821) positive 4 small 47 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 1821).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 1821) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass1821S47
