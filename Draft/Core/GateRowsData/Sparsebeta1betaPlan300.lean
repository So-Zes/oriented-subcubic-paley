module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan300

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes5118 : Array Nat := (wordBlock 8 60 0xa3a36565a3a3652ba3a3652ba3a30000a3a30000a3a30000a3a30000a3a36565a3a36565a3a3652ba3a3652ba3a30000a3a30000a3a30000a3a30000 ++
      wordBlock 8 4 0xa3a36565).toArray
def d5118 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 4), .directed (.low 4) (.low 1), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x5f5e5e505050505f5f5e5e50505050 ++
      wordBlock 2 4 0x5f).toArray.map (fun i => commands[i]!)⟩

def b5118_0 : List Nat := wordBlock 22 60 0x6834f9a0d30603d7180f475fa7617e9c35f80997dffc5a96696a5854d95c9365564c69a931a4e4a4531291374a04e12812341fcb107f103e0ba4f82e23db590f6d4f397b14e5eb72d8ae0b62a32d5fe4b57d626cda09b35a26379098dd6254b2c952a8252b0494a9e212698849981cc0387300714202c507fd12f40c4bcf510bda842f4e0a12c4284aa097cb425f26088714221b7071c581c6fa04c418130ea046bbc11ae8 ++
      wordBlock 22 40 0xbf494afd228be5fa6f97c6b4dc52d36eab48726d21adb35b06cd6a5a0580a815df9b483a6d20798effa63bf796b6ba5ad8b96a5a25a953945e7a5177b83a2de0e8b07b75a1edd5a7b604ded7e97a018de805c77a94ddea4c777b75ddeb37745dddd14d72eae5cbaa468cb09a32b4
theorem h5118_0 : d5118.checked b5118_0=true := by decide +kernel

def b5118_1 : List Nat := wordBlock 23 60 0x9805ab2fe0ae5fc0449f2fd93e5b527c22e4f837c9eaf393d5a1276f324edd84990c49321511f41023e81cc547348a4361134016267f14324e38649b90bfd7e17fac4267b184cf1d0746860e8bf41bb21837634f9ec1df3d6ebe2fff7c5faaf68325ed056bc5c47778c6eee5305dca4bbb38757670b2ea8995d5124b6c6c36d8d40d9de59b36243667826931b2d262bda338d34622268be20d01715a02d83368ec66b70ccd4eb980ead301d30 ++
      wordBlock 23 40 0xbab67f6b4bd2d69735aad70b55ac562bfc2c57f1588a6cb114bd61405ec2804d84ac2b095315d4632ba8b157462eae8c415d109aba1fe562d68ac5aa750124ea0242d3b98ba772fb46082e8c0fb515c87a2b8e544793688f1fd10828a17a4140612680c1a4cd6d199ad6b322f26645d6cc02ea
theorem h5118_1 : d5118.checked b5118_1=true := by decide +kernel

def b5118_2 : List Nat := wordBlock 24 60 0x84c4f8838a9d838a8882fc9782fc827f76487f76337f6e3e7f6e297f66347f661f7f5e2a7f5e157c0e717c0e637971b17971aa7847a678478a776413776405752ea9752e9b74a0a374a09572963872962a70355c7035556f06dd6f06c16dfff26dffeb6d71ec6d71e56927a76927a067652667650a6683e26683d4618dd4618dbf6188e96188e2617dc0617dab6044bd6044b65faead5faea65f20955f208e5e8a855e8a7e5e7f715e7f6a5e69ec5e69d75d5b4d ++
      wordBlock 24 40 0x9c2ee69c26f19c26dc9c1ee79c1ed29c16dd9c16c89a4fd49a4fcd9a3fc09a3fb99a325a9a32539a2fac9a2fa59320fa9320f39310e69310df9303809303799300d29300cb927a52927a3d8f4f858f4f778f421f8f42118f3a158f3a078f34b98f34ab8d0e318d0e2a8717c58717b785c00785bff284c4ff
theorem h5118_2 : d5118.checked b5118_2=true := by decide +kernel

def b5118_3 : List Nat := wordBlock 24 60 0xc39d1dc13e6fbf32b6bf32a1be0365be0349bd8f61bcfd4cbcfd37bc6f46bc6f31ba62a0ba553aba4d30ba47d4b8e7d8b8e7bcb661aeb66192b58120b58112b2e310b2e309b22c37b0f465b0d58eb0d587aea024aea01dae121eae1217ac0797ac0789a9c834a9c82da8a9dca899c8a88c62a889b4a72414a72406a35b3ba35331a34b27a3431da29906a298ffa17db2a17daba0d7ffa0d7ea9dabe29dabd49d9e7c9d9e6e9d96729d96649d91169d91089c2efb ++
      wordBlock 24 9 0xc7b7f7c7b7e9c6609bc6608dc53118c42b31c42b23c3dc30c39d2b
theorem h5118_3 : d5118.checked b5118_3=true := by decide +kernel

def bad5118 : List Nat := ((b5118_0 ++ b5118_1) ++ (b5118_2 ++ b5118_3))
theorem ok5118 : d5118.checked bad5118=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h5118_0 h5118_1) (PointBits.Chart.checked_append _ h5118_2 h5118_3))

end Seven.GateBits.Sparsebeta1betaPlan300
