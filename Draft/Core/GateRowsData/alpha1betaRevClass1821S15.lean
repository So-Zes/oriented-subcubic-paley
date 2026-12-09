module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the alpha1betaRev gate -/

namespace Seven.GateCore.alpha1betaRevClass1821S15

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0xab9c76aae71d7ab9c756ac94a0ab2527eac949cab2526aaa820caaa082eaa8208aaa081aaa5f75aa97dbea89a58aa26952a6b504a9ad40ea6b502a9ad3fea6652ca9994a6943355a50cd4a943350a50cd3e940b70a502db293c825a4f208293c7e8a48ce0292337da46e32e91b8c8a46e31a91b8c5a3f6e428fdb8fa3f6e328fdb8aa3ecc468fb30ca3723ea8dc8f9a3699968da662a3699828da65fa2e4f468b93cea2e4f328b93cba2867e28a19f69dcd3967734e09d5e9c2757a6d9c3b55670ed4f ++
      GateBits.wordBlock 26 60 0xb809c92e02723b809c8ae0271fb3695cacda56fb35f68acd7d9bb35f652cd7d93b35f642cd7d8eb35f636cd7d8cb35f61acd7d7fb35f5eecd7d78b358056cd6010b2cabaecb2ae5b2536c2c94dafb2536b2c94daab1cec72c73b18b15f922c57e44b154e92c553a2b154da2c55366b154d96c55364b1417c6c505f0b1417bec505eeb1417b6c505ecb1417aec3491ab0d2462c348bfb0c78eac31e38ac3b196b0ec60ac29c1ab0a705ac29c0ab0a700abc9e1aaf2785aba885aaea213aba868eae71db ++
      GateBits.wordBlock 26 60 0xc044d2b011347c044d03011339c044cd7011332c044caf011329c02b4ef00ad36c022a97008a9fbf9e046fe780ebf9e032fe780bbf3f8eafcfe38bf3f8defcfe36bf3f6bafcfdadbf380d6fce034bf380cefce032bf380c6fce030bf380befc905abf24162ea5e84ba97a0eea5e82ba979feea1925ba86482e85eb2ba17ac6e85eb0ba17ab6e7e3fab9f8fdee68f1cb9a3c6ee45a3cb9168eae441e0b91077ee44131b8fd0aee3f42ab8fd0a6e3f426b88dd5ae23755b86fc06e1befeb86fbf2e1befb ++
      GateBits.wordBlock 26 57 0x323d0a4c8f428f220bc7c882f1b220bc5c882f0b220bc0c882ee7220bb2c882eaf220ba4c882e8b220b9dc882e7321d0d0c87433721561bc85585720018ac80061b20013dc8004f320013bc8004e31f78e0c7de37f1f78dec7de3771f78dcc7de36f1f78dac7d41831f505fc75992f1d6646c6fb1db1bec72c6faf031ba978c6ea5d3199944c66650f199942c6664ff071792c1c5e3f049d08c12741b03300ec0cc037032fc8c0a5d4302974fc044d5701134ec044d3301134b

def bans : List PortPair := [(1,3),(2,3),(1,4),(2,4),(3,4),(0,5),(2,5),(0,6),(5,6),(0,7),(1,7),(3,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (1414803968,⟨1,(0,4),[],[]⟩),
  (1951674880,⟨1,(0,4),[],[]⟩),
  (1448358400,⟨0,(0,0),[(4,6)],[]⟩),
  (1985229312,⟨0,(0,0),[(4,6)],[]⟩),
  (1901342992,⟨1,(0,1),[],[]⟩),
  (1934897424,⟨1,(0,3),[],[]⟩),
  (1985229072,⟨1,(0,5),[],[]⟩),
  (558903824,⟨0,(0,0),[(1,3)],[]⟩),
  (1901081104,⟨0,(0,0),[(1,3)],[]⟩),
  (1917858320,⟨0,(0,0),[(1,3)],[]⟩),
  (592458256,⟨1,(0,3),[],[]⟩),
  (1934635536,⟨1,(0,3),[],[]⟩),
  (642789904,⟨1,(0,5),[],[]⟩),
  (1984967184,⟨1,(0,5),[],[]⟩),
  (1913926160,⟨1,(0,1),[],[]⟩),
  (1981035024,⟨0,(0,0),[(2,6)],[]⟩),
  (1917071888,⟨0,(0,0),[(1,3)],[]⟩),
  (642003472,⟨0,(0,0),[(1,3)],[]⟩),
  (1984180752,⟨0,(0,0),[(1,3)],[]⟩),
  (559165968,⟨1,(0,1),[],[]⟩),
  (1096036880,⟨1,(0,1),[],[]⟩),
  (1364472336,⟨1,(0,1),[],[]⟩),
  (1901343248,⟨1,(0,1),[],[]⟩),
  (1112814096,⟨1,(0,2),[],[]⟩),
  (1381249552,⟨1,(0,2),[],[]⟩),
  (1918120464,⟨1,(0,2),[],[]⟩),
  (592720400,⟨1,(0,3),[],[]⟩),
  (1129591312,⟨0,(0,0),[(1,3)],[]⟩),
  (1934897680,⟨1,(0,3),[],[]⟩),
  (609497616,⟨0,(0,0),[(1,3)],[]⟩),
  (1414803984,⟨1,(0,4),[],[]⟩),
  (1951674896,⟨1,(0,4),[],[]⟩),
  (643052048,⟨1,(0,5),[],[]⟩),
  (1179922960,⟨1,(0,5),[],[]⟩),
  (1448358416,⟨1,(0,5),[],[]⟩),
  (1985229328,⟨1,(0,5),[(1,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 10 1821).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 10 1821) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 10 1821).kinds 15)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 10 1821) positive 4 small 15 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 10 1821).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 10 1821) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.alpha1betaRevClass1821S15
