module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass1722S0

open GateTable

def small : List ℕ := GateBits.wordBlock 22 57 0x2b6b8fad8e16b6382ad1a7ab4142acb87ab2b70ac84beb167790f52a43540906166412fd8fff6a3ffd98ff4ae3ea628f9ed1eee857a2ecdd06fc731f0dcc69d5783015d8b656ef455bbcf56d9cd5a34f568285590b0562d51153bd3e02f0e8d8e39b56ce6cc82b0240802051d1b1c737591cd9900738d01ce3006394018e4804e09013820043d6010f4c0311400c4440188c00622800b920017940030b

def bans : List PortPair := [(0,2),(1,2),(3,4),(0,5),(4,5),(1,6),(1,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985217024,⟨0,(0,0),[(0,2)],[]⟩),
  (1985225216,⟨0,(0,0),[(0,2)],[]⟩),
  (1934897664,⟨0,(0,0),[(0,2)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,2)],[]⟩),
  (1985085968,⟨0,(0,0),[(0,2)],[]⟩),
  (1948516880,⟨0,(0,0),[(0,2)],[]⟩),
  (1982071312,⟨0,(0,0),[(0,2)],[]⟩),
  (1951662608,⟨0,(0,0),[(0,2)],[]⟩),
  (1985217040,⟨0,(0,0),[(0,2)],[]⟩),
  (1884557840,⟨0,(0,0),[(0,2)],[]⟩),
  (1918112272,⟨0,(0,0),[(0,2)],[]⟩),
  (1985221136,⟨0,(0,0),[(0,2)],[]⟩),
  (1984963088,⟨0,(0,0),[(0,2)],[]⟩),
  (1948525072,⟨0,(0,0),[(0,2)],[]⟩),
  (1982079504,⟨0,(0,0),[(0,2)],[]⟩),
  (1951670800,⟨0,(0,0),[(1,7)],[]⟩),
  (1985225232,⟨1,(6,7),[],[]⟩),
  (1984967184,⟨0,(0,0),[(0,2)],[]⟩),
  (1985098256,⟨0,(0,0),[(0,2)],[]⟩),
  (1948529168,⟨0,(0,0),[(0,2)],[]⟩),
  (1982083600,⟨0,(0,0),[(0,2)],[]⟩),
  (1949577744,⟨0,(0,0),[(0,2)],[]⟩),
  (1983132176,⟨0,(0,0),[(0,2)],[]⟩),
  (1884566032,⟨0,(0,0),[(0,2)],[]⟩),
  (1918120464,⟨0,(0,0),[(0,2)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,1)],[]⟩),
  (609497616,⟨0,(0,0),[(0,5)],[]⟩),
  (1951674896,⟨0,(0,0),[(1,7)],[]⟩),
  (643052048,⟨0,(0,0),[(0,5)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,2),(1,7)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 1722).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 1722) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 1722).kinds 0)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 1722) positive 4 small 0 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 1722).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 1722) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass1722S0
