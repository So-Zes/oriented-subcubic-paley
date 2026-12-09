module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass5134S33

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0x6dd7d35b75f316ce6b81b39ad26ce611db3982b6ce5665b395926ce562db3957d6ce4badb392cf6ce40d9b3902f6ce2b85b38acc6ce2b15b38abe66aa2199aa87866a976d9aa5d866a97459aa5ca66a97219aa5c066a96fd9aa5be66a96f59aa5bc66a96ed9aa5ba659b9ad966e646598f219663b86598ecd9663ac6598ead9663aa6598ea59663a86598e9d9663a66598e959663a4653507194d4006533b0194cebf6533aed94ceba6533ae594ceb86533add94ceb66533ad594ceb26533a9194cea0 ++
      GateBits.wordBlock 26 60 0x7c29b8df0a6d57b26661ec998a7b23bd5ec8ed97b230c9ec8c247abe9e1eafa637abe7a9eab4a07aad265eab4927aad211eab1f27aac7adeab1e47aac759eaa9e87aaa785eaa9da7aaa731eaa49a7aa924deaa48c7aa9215eaa47e7aa91ddeaa47074ff5edd3fd7474feb51d3fab874fe0d1d3f81174fd5c5d3f56a74fc0a9d3f01574fc039d3f00774fb5b9d3ed6774fb581d3ed52739068dce419c7390461ce410a73903d5ce40ee738e439ce38eb6dd93e9b764f36dd7e79b75f976dd7e41b75f82 ++
      GateBits.wordBlock 26 60 0x8a861da2a186f8a861a22a18618a8616a2a1853899f2f6267cb6899e83e267a08899e8062679f3899dd8626775a899bd5e266f5089803ea26003989800ca247152891c52e246c19891b02e24613e89184de094b118252bf2094863825213a0948478252102094829825206e076e1c81db83a076b6e81dad820765ef81d97a207636481d8d7607635681d8d220760af81d826a075e0881d77ea075de581d7779f0d0ef7c3432df0d0bd7c2dbddf0b6e97c2bbb5f0aedf7c2a645f0a98a7c2a60df0a975 ++
      GateBits.wordBlock 26 57 0x246fed991bfaf646fc2491bf07646f6cf91bdace4334db90cd3364334b890cd2c643322d90cc87e43320a90cc80e432f7f90cbdc6432f5c90cbd5643277590c9dba43276790c9d8243275990c9d4a43274b90ae81e42b9da90ae74e41251890492d241249f9037ea240df9390373ea40dce590353c240d4db903535240d4cd9033e5240cf7f8a910362a43ff8a90c422a288a8a8a1d62a286e8a8a19e2a20808a881ae2a20648a881762a1b248a86c3e2a1b088a86c062a187d

def bans : List PortPair := [(0,2),(0,3),(2,3),(0,4),(3,4),(1,5),(2,5),(1,6),(3,6),(4,6),(1,7),(5,7),(6,7)]

def plans : List (ℕ × ClassPlan) := [
  (844378624,⟨1,(3,0),[],[]⟩),
  (1112814080,⟨0,(0,0),[(3,4)],[]⟩),
  (1918120448,⟨1,(5,0),[],[]⟩),
  (643052032,⟨0,(0,0),[(3,4)],[]⟩),
  (911487488,⟨1,(3,0),[],[]⟩),
  (1179922944,⟨0,(0,0),[(3,4)],[]⟩),
  (1985229312,⟨1,(5,0),[],[]⟩),
  (89207312,⟨1,(0,1),[],[]⟩),
  (1968255504,⟨0,(0,0),[(0,7)],[]⟩),
  (105984528,⟨1,(0,1),[],[]⟩),
  (1985032720,⟨0,(0,0),[(0,7)],[]⟩),
  (642920976,⟨1,(2,1),[],[]⟩),
  (911356432,⟨1,(3,1),[],[]⟩),
  (1985098256,⟨1,(5,1),[],[]⟩),
  (1912877584,⟨0,(0,0),[(2,7)],[]⟩),
  (637809168,⟨0,(0,0),[(3,4)],[]⟩),
  (1979986448,⟨0,(0,0),[(2,7)],[]⟩),
  (642003472,⟨1,(2,1),[],[]⟩),
  (1984180752,⟨0,(0,0),[(2,7)],[]⟩),
  (542388752,⟨1,(2,0),[],[]⟩),
  (810824208,⟨0,(0,0),[(3,4)],[]⟩),
  (1079259664,⟨1,(4,1),[],[]⟩),
  (1884566032,⟨1,(5,1),[],[]⟩),
  (39072272,⟨0,(0,0),[(3,4)],[]⟩),
  (844378640,⟨1,(3,1),[],[]⟩),
  (1112814096,⟨1,(4,1),[],[]⟩),
  (1918120464,⟨1,(5,1),[],[]⟩),
  (89403920,⟨1,(0,1),[],[]⟩),
  (626274832,⟨1,(2,1),[],[]⟩),
  (1163145744,⟨1,(4,1),[],[]⟩),
  (1968452112,⟨1,(5,1),[],[]⟩),
  (106181136,⟨1,(0,1),[],[]⟩),
  (643052048,⟨1,(2,1),[],[]⟩),
  (911487504,⟨1,(3,1),[],[]⟩),
  (1179922960,⟨1,(4,1),[],[]⟩),
  (1985229328,⟨1,(5,1),[(3,4)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 5134).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 5134) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 5134).kinds 33)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 5134) positive 4 small 33 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 5134).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 5134) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass5134S33
