module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass583S11

open GateTable

def small : List ℕ := GateBits.wordBlock 24 60 0xbb6923bb439fbb1e1bbaf897bad313ba6129b9a53ab97fb6b95a32b934aeb90f2ab8e9a6b8c422b230fdb203cfb1de4fad524aad2cc6ad0742ace1beacbc3aac96b6ac7132ac4a25ac24a1abff1dabd999abb415ab8e91ab690da89fc3a356f6a204cda1df49a1b9c5a19441a16ebda14939a123b59bdaa59bb5219b8f9d9b6a199b44959b1f119af98d99cd0d99a789998205995c819936fd99117998ebf598c64198a0bd987b399855b5983031980aad97e529 ++
      GateBits.wordBlock 24 15 0xc5f9adc5aea6c53c02c2e51fc2bf9bc29a17c27493c24f0fc2298bc20407c1b799c14181c1218bbbb42bbb8ea7

def bans : List PortPair := [(1,2),(0,3),(2,3),(1,4),(1,5),(2,5),(4,5),(0,6),(1,6),(4,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1985163776,⟨0,(0,0),[(0,3)],[]⟩),
  (1983132160,⟨0,(0,0),[(0,4)],[]⟩),
  (1934897664,⟨0,(0,0),[(0,3)],[]⟩),
  (911487488,⟨0,(0,0),[(0,4)],[]⟩),
  (1985229312,⟨0,(0,0),[(0,4)],[]⟩),
  (1968443408,⟨0,(0,0),[(0,5)],[]⟩),
  (1985220624,⟨0,(0,0),[(0,5)],[]⟩),
  (1968386064,⟨0,(0,0),[(0,5)],[]⟩),
  (1985163280,⟨0,(0,0),[(0,5)],[]⟩),
  (1932800016,⟨0,(0,0),[(0,3)],[]⟩),
  (1983131664,⟨0,(0,0),[(0,3)],[]⟩),
  (1934897168,⟨0,(0,0),[(0,3)],[]⟩),
  (894709776,⟨0,(0,0),[(0,5)],[]⟩),
  (1968451600,⟨0,(0,0),[(0,5)],[]⟩),
  (911486992,⟨0,(0,0),[(0,5)],[]⟩),
  (1985228816,⟨0,(0,0),[(0,5)],[]⟩),
  (1984958992,⟨0,(0,0),[(0,1)],[]⟩),
  (1912869392,⟨0,(0,0),[(0,2)],[]⟩),
  (1979978256,⟨0,(0,0),[(0,2)],[]⟩),
  (1918112272,⟨0,(0,0),[(1,4)],[]⟩),
  (1968443920,⟨0,(0,0),[(1,4)],[]⟩),
  (1985221136,⟨0,(0,0),[(1,4)],[]⟩),
  (1982870032,⟨0,(0,0),[(0,1)],[]⟩),
  (1934635536,⟨0,(0,0),[(0,1)],[]⟩),
  (911225360,⟨0,(0,0),[(0,1)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,1)],[]⟩),
  (1912812048,⟨0,(0,0),[(0,2)],[]⟩),
  (1979920912,⟨0,(0,0),[(0,2)],[]⟩),
  (1918054928,⟨0,(0,0),[(1,3)],[]⟩),
  (1968386576,⟨0,(0,0),[(1,3)],[]⟩),
  (1985163792,⟨0,(0,0),[(1,3)],[]⟩),
  (839135760,⟨0,(0,0),[(0,2)],[]⟩),
  (1912877584,⟨0,(0,0),[(0,2)],[]⟩),
  (1929654800,⟨0,(0,0),[(0,2)],[]⟩),
  (906244624,⟨0,(0,0),[(0,2)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,2)],[]⟩),
  (1916023312,⟨0,(0,0),[(0,2)],[]⟩),
  (1932800528,⟨0,(0,0),[(0,2)],[]⟩),
  (1983132176,⟨0,(0,0),[(0,6)],[]⟩),
  (844378640,⟨0,(0,0),[(0,2)],[]⟩),
  (1918120464,⟨0,(0,0),[(1,4)],[]⟩),
  (1934897680,⟨0,(0,0),[(1,4)],[]⟩),
  (357839376,⟨0,(0,0),[(1,5)],[]⟩),
  (894710288,⟨0,(0,0),[(0,2)],[]⟩),
  (1968452112,⟨1,(0,7),[],[]⟩),
  (374616592,⟨0,(0,0),[(1,5)],[]⟩),
  (643052048,⟨0,(0,0),[(1,4)],[]⟩),
  (911487504,⟨0,(0,0),[(0,6)],[]⟩),
  (1448358416,⟨0,(0,0),[(1,6)],[]⟩),
  (1985229328,⟨0,(0,0),[(1,4),(5,6)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 583).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 583) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 583).kinds 11)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 583) positive 4 small 11 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 583).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 583) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass583S11
