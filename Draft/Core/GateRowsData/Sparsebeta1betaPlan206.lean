module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan206

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3187 : Array Nat := (wordBlock 8 60 0xa3a30909a3000900a3a32b098100810081a38109a3a32b090000000000000000000000000000000000000000000000000000000000a300a3 ++
      wordBlock 8 60 0x8100810000000000000081000000000000000000000000000000000000000000000000000000000000000000a3002b00 ++
      wordBlock 8 8 0x0).toArray
def d3187 : Chart :=
  let commands : Array Action := #[.directed (.low 1) (.low 5), .empty, .directed (.low 4) .zero, .directed (.low 5) (.low 1), .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 3 60 0x24901205101a86182201a249249249249249249249208 ++
      wordBlock 3 60 0x249249249861249261249249249249249249249249059 ++
      wordBlock 3 8 0x249249).toArray.map (fun i => commands[i]!)⟩

def b3187_0 : List Nat := wordBlock 23 60 0x7e03fafac6d9f252d39a0be7313a2e5f8b5cb93d39726b72e49ae074d1bf61a36cfff62d746c5ad358aa623154815f9008b91ff96f051293706526d00a4518148a0b26735544191c83acbd0753f20d3f541a756799cf0f174a1d9d9e316c6e62d6a8c556218aa752b24a044b0b483ae610753f20d4c041a828784a68aa63110c6f4218b5441ab08835361042f41f84a83bbcd8742030d427619a4b82feff055e0a0978dc0ecbac17d1f01d9aa ++
      wordBlock 23 40 0xd5770daabf8b40d3de4ebb3c5241189ec6f1337e6226acbf47197d1312e0f965a73bdb4e75d69ce42d28ced8e51ea5a5f148fd9e90899509bc8a089ff3f673e74c1fccd60f94148b27cc8e4f973c9f2d8923ccd23a33a42403473a128ab36d06fa620d96b41b2b88364f9014906010a0bf3aa5
theorem h3187_0 : d3187.checked b3187_0=true := by decide +kernel

def b3187_1 : List Nat := wordBlock 24 60 0x9a268f9a25cb9a25079a237f9a22bb9a21f79999af995859969e5b95f29995dd2995bd0195876994937b91734c8e69788e69698e692d8dfe3c8deeec8de7448cdede8c9ec78acc748acaec8ac8a08ac7dc8ac6548ac4cc8ac4088ac3448a599c8879a086a13c869684866ba48660ec85c94a84e9b48341a68340e283401e833e96833dd2833d0e833c4a8339fe82bc6e81ef157f18817ef8597ed8317eb8097c7f607c351275ca96747fff74000a6fd7d26be85f ++
      wordBlock 24 40 0xbaf624baf560ba6d18b771e6b771c4b6f2c2b62707b626cab41179b39192b246b5aed1a5aec255aebaadadbc9aadb4f2adb11ead3211ad08b9ad0421abdc6ca688afa5bd17a53d5ea53d40a53d31a4fd04a4d3aca4cf14a327da9ed3089d88879d884b9d882d9d52e29d4b3a9d47669c9ad09a299f9a2753
theorem h3187_1 : d3187.checked b3187_1=true := by decide +kernel

def b3187_2 : List Nat := wordBlock 24 55 0xe2bf22e0e6bee0dc06e0b126e0a66ee07a2ee07a09daff7fd799bfd7844fd76427d72e8fd67aa9d67a98d4a845d4a6bdd4a471d4a3add4a225d4a09dd49fd9d49f15d4356dcec59dcec585ce8604ce45aece458ccbcae6c8f452c8d42ac8b402c893dac690dbc6909bc4e871c4e7adc4e6e9c4e561c4e49dc4e3d9c4e315c4e0c9c46339bfa67fbfa667bddc1abddbddbd6e94bafd08bafabcbaf9f8baf934baf870baf6e8
theorem h3187_2 : d3187.checked b3187_2=true := by decide +kernel

def bad3187 : List Nat := (b3187_0 ++ (b3187_1 ++ b3187_2))
theorem ok3187 : d3187.checked bad3187=true :=
  (PointBits.Chart.checked_append _ h3187_0 (PointBits.Chart.checked_append _ h3187_1 h3187_2))

end Seven.GateBits.Sparsebeta1betaPlan206
