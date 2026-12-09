module

public import Draft.Core.GateClassMaskBank
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Signed named exceptions of the beta1beta gate -/

namespace Seven.GateCore.beta1betaClass436S29

open GateTable

def small : List ℕ := GateBits.wordBlock 26 60 0x72d177dcb45d1724e22dc9386171dc46dc7710d71cadbdc72b6171cad4dc72b29714786dc51df170c4435c310c77040f55c103ab7040e3dc103816bb54ddaed5296bb546daed4f16bb5355aed4736bb5045aed3af6bb4d35aed3316bb4badaed2dd6b27451ac9cb26b27259ac9c886b271e9ac9c506b26fb9ac9b8c6b26d51ac9b2a6b26b21ac9aac6aa3d79aa8f426a0fe25a83f276a0fb15a83eb76a0fa35a83e716a0f98da83e556a0f805a83d9f6a0f59da83d3d69a8125a6a03b6909075a423e5 ++
      GateBits.wordBlock 26 60 0x80087ea0021d080086d20021a67f910adfe43e57f8ddb9fe37527f85309fe14b47f85299fe14987f85229fe147c7f851b9fc37017f0dbcdfc36c97f0dab5fc2a527f0a8a1fa05697e8148dfa04c07e7e949f9fa287e7e831f9f9fe7e0720df81c3d79e2d91e78b107982755e609c779825d9e6095a7982531e6093e795f809e57de678dc399e370bc7858ef1e1636877d5a11df567677d5931df563077751e9ddd45e7752531dd49227752419dd48f872e2e65cb8b8b72e2df5cb8b5372e29d5cb8a3d ++
      GateBits.wordBlock 26 60 0x8ee8eb23a07958e819ce3a06658e809263a023b8e808b63a02038df3dca37cf128df3bda35e7d98d79f2e35e7bd8d79e4e357c588d5f01233722d8cdc79e336f208cdbbda336eda8cdbb323161e88c58652211cd9884724e1f0fa187c3d6e1d0269874096e1d024d874088e1b18b086c62521b181586c5fe61b17eb86c5f761af53f86bd41e190add8642a9618e8078639fe618e7cf8639ece16dab385b6a9604f7f9813dce604f701809477a0251c2808bcca022f08808bbb2022ede801458e00511d ++
      GateBits.wordBlock 26 57 0x25ae06596b80ee5ad76196b5ca65a91b596a469e5a919996a462e5a917d96a45be5a9161963d87e58f611963d3e256c61195b180e56c5f595b172e56bcd595af31e54afb9952be06546a0d951a7fe5469d5951a6e652603a9498042525f4a9497356525cc79497276525c819427936509e239413e76504f8f9413d96504f4993a44564e90eb8f872e63e1cab8f872763e1c738f6d0de3db4298f03e3e3c0f818f03dce3c0f658f03d5e3c0f498f03cee3ba6ff8ee9bc63ba400

def bans : List PortPair := [(1,2),(1,3),(2,3),(1,4),(3,4),(0,5),(0,6),(2,6),(3,6),(5,6),(0,7),(4,7),(5,7)]

def plans : List (ℕ × ClassPlan) := [
  (1948529152,⟨0,(0,0),[(2,3)],[]⟩),
  (1982083584,⟨0,(0,0),[(2,3)],[]⟩),
  (1949577728,⟨1,(0,3),[],[]⟩),
  (1983132160,⟨1,(0,3),[],[]⟩),
  (1984180736,⟨0,(0,0),[(2,3)],[]⟩),
  (1951674880,⟨1,(0,5),[],[]⟩),
  (1985229312,⟨1,(0,7),[],[]⟩),
  (1712599056,⟨1,(0,1),[],[]⟩),
  (1981034512,⟨1,(0,1),[],[]⟩),
  (1716793360,⟨0,(0,0),[(1,5)],[]⟩),
  (1985228816,⟨0,(0,0),[(1,5)],[]⟩),
  (1981952528,⟨1,(0,2),[],[]⟩),
  (1983001104,⟨1,(0,3),[],[]⟩),
  (1985098256,⟨1,(0,5),[],[]⟩),
  (1947480592,⟨0,(0,0),[(2,3)],[]⟩),
  (1712599568,⟨1,(0,1),[],[]⟩),
  (1981035024,⟨1,(0,1),[],[]⟩),
  (1898197520,⟨1,(0,2),[],[]⟩),
  (1948529168,⟨1,(0,2),[],[]⟩),
  (1713648144,⟨1,(0,2),[],[]⟩),
  (1982083600,⟨1,(0,2),[],[]⟩),
  (1899246096,⟨0,(0,0),[(2,3)],[]⟩),
  (1949577744,⟨1,(0,3),[],[]⟩),
  (1983132176,⟨1,(0,3),[],[]⟩),
  (1900294672,⟨1,(0,4),[],[]⟩),
  (373568016,⟨0,(0,0),[(2,3)],[]⟩),
  (642003472,⟨1,(0,2),[],[]⟩),
  (1715745296,⟨1,(0,4),[],[]⟩),
  (1984180752,⟨1,(0,4),[],[]⟩),
  (1901343248,⟨1,(0,5),[],[]⟩),
  (341062160,⟨0,(0,0),[(2,3)],[]⟩),
  (1951674896,⟨1,(0,5),[],[]⟩),
  (374616592,⟨0,(0,0),[(2,3)],[]⟩),
  (643052048,⟨0,(0,0),[(4,5)],[]⟩),
  (1716793872,⟨1,(0,5),[],[]⟩),
  (1985229328,⟨1,(0,5),[(2,3)],[]⟩)]

private theorem positive : 0 < (portList (packedStencil 3 436).kinds).length := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem separated : ClassPlan.separated (packedStencil 3 436) positive bans=true := by decide +kernel

theorem signatures : small.all (signatureFits (packedStencil 3 436).kinds 29)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem computed : ClassPlan.masked (packedStencil 3 436) positive 4 small 29 bans plans=true := by decide +kernel

theorem extension (bad : List ℕ) (directions : ℕ)
    (incl : ∀ w ∈ bad, signatureFits (packedStencil 3 436).kinds directions w=true → w ∈ small) :
    ByClass (packedStencil 3 436) bad directions := by
  apply ClassPlan.bank_masked separated _ computed
  intro w hw sig
  have found := incl w hw sig
  exact ⟨found,List.all_eq_true.1 signatures w found⟩

end Seven.GateCore.beta1betaClass436S29
