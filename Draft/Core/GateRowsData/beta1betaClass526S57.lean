module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass526S57

open GateTable

def small : List ℕ := GateBits.wordBlock 26 51 0x2446e9c90ec0a241a2f08ae36422b174489bf3520d0114832d8320aaeb0828f8960a3e24828f85e0a3e13828ee320a3b5b8239a92089b9c7c67229ec61737add389d7ceea75ea599d5c1b275670b9cf777473b1275cec3d973aef81cebbdd73aef59cebbd46f48c4dbcb2876e4508db833226e0cc85b8330d6e0cc2db82e0c6e0b6a9b4ee336d1f69da00ada6802ac19e6b46679ac8d9bf04066896259a257466060f1963643

def bans : List PortPair := [(0,2),(1,2),(0,3),(1,3),(2,3),(1,4),(2,4),(1,5),(3,5),(4,5),(0,6),(4,6),(5,6),(0,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1982083584,⟨0,(0,0),[(2,4)],[]⟩),
  (1918120448,⟨0,(0,0),[(2,4)],[]⟩),
  (1985229312,⟨0,(0,0),[(4,5)],[]⟩),
  (642789904,⟨0,(0,0),[(0,5)],[]⟩),
  (911225360,⟨0,(0,0),[(0,5)],[]⟩),
  (1984967184,⟨0,(0,0),[(0,5)],[]⟩),
  (637809168,⟨0,(0,0),[(0,4)],[]⟩),
  (906244624,⟨0,(0,0),[(0,4)],[]⟩),
  (1979986448,⟨0,(0,0),[(0,4)],[]⟩),
  (1898197520,⟨0,(0,0),[(2,4)],[]⟩),
  (1931751952,⟨0,(0,0),[(0,3)],[]⟩),
  (639906320,⟨0,(0,0),[(0,3)],[]⟩),
  (1176777232,⟨0,(0,0),[(0,3)],[]⟩),
  (1982083600,⟨0,(0,0),[(0,3),(2,4)],[]⟩),
  (1901343248,⟨0,(0,0),[(4,5)],[]⟩),
  (1112814096,⟨0,(0,0),[(0,3)],[]⟩),
  (1381249552,⟨0,(0,0),[(0,3)],[]⟩),
  (1918120464,⟨0,(0,0),[(2,4)],[]⟩),
  (1934897680,⟨0,(0,0),[(0,3)],[]⟩),
  (374616592,⟨0,(0,0),[(0,6)],[]⟩),
  (643052048,⟨0,(0,0),[(4,5)],[]⟩),
  (911487504,⟨0,(0,0),[(0,4)],[]⟩),
  (1179922960,⟨0,(0,0),[(0,3)],[]⟩),
  (1448358416,⟨0,(0,0),[(0,3)],[]⟩),
  (1985229328,⟨0,(0,0),[(0,3),(4,5)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 526).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 526) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 526).kinds 57)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 526) positive 4 small 57 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 526).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 526) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass526S57
