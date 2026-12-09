module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan302

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes5132 : Array Nat := (wordBlock 8 60 0xa3a32b65a3a36565a3a36565a3a30000a3a30000a3a3a300a3a3a300a3a32b65a3a32b65a3a36565a3a36565a3a30000a3a30000a3a3a300a3a3a300 ++
      wordBlock 8 4 0xa3a32b65).toArray
def d5132 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 4), .directed (.high 2) (.low 2), .directed (.low 4) (.low 1)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x5e5a5a505054545e5e5a5a50505454 ++
      wordBlock 2 4 0x5e).toArray.map (fun i => commands[i]!)⟩

def b5132_0 : List Nat := wordBlock 22 60 0x9caa7e72a9198effa63bf796a5a25a95391e62e4797684af1612bbe83c00e0efd97ba09dee7fd7b356decd31771045dc3e7703f4dc0fb76834f9a0d30633a918ce7a5f80997dffc5a20d56882e4a0f99283d1425aa90968e42307908c093e20c0f881b3da020f67f32d957cb653c2d552cb5528250adc94294233fe88cfec21665485972040bd0102e603a0a00e81a0361000d8240320b00c81002564c0958c01d5ac07564 ++
      wordBlock 22 40 0xe81bcba06ebe79b2b9e6c3e3250f8c920e02b1780ab0db1b0f6c6a0d9e84b679aed9a8c36699ad61d5f5872dd26367498afd1c9a347236d15dab45706d01717405b0cdb9eb36de4cd394b34e20c669a719a46c36eeb0dbb3be5fa6f97c6b35b06cd6a5afd5f6bf56fa6b9a29ae53
theorem h5132_0 : d5132.checked b5132_0=true := by decide +kernel

def b5132_1 : List Nat := wordBlock 23 60 0xbc80ed72c016e57f4daad70b55ac5698acad3144585ad6b0b55961002ac1ff05736c0ae6d2d5c27beb813dd6f267a9843353060e89b6e5136c0a17a413feb927fd6ecfd4c89fa9593f12d27e24c4d95bd9b2b6d301646602b74bf57d97eab5278ba64f1634990c493215123e71e47cd248625190bfab2108a639222c7234b8a4361090566120a5c1a32683463106216a0c42641338e8266f2f791e1ef238bcb4d8796758ef18ddd29953a531c ++
      wordBlock 23 40 0xd451f9a8a3bb5146cea28d2d44ff9a49e9f493d068dc9fd1b931a2594f44b266893c1d12759a2196f4432368863fd10c71a216af3b29367650ace7f459cfe1b341f16683d4cbdba597b7130c037618059c13a9d827502fd756dfaea6bf114d7e2246f425c5e84a3bcc9217991eef2da15e564a
theorem h5132_1 : d5132.checked b5132_1=true := by decide +kernel

def b5132_2 : List Nat := wordBlock 24 60 0x86f24186f23386ea4586ea3e86e23b86e23486e04985bba385bb8e7e677d7e67617e20fe7e20e97e10ff7e10f87e10f17e10ea7e10e37e10dc7e10d57e0fe37d88fe7d88f07d7bad7d7b917d63c27d63987b52eb7b52e479e7a079e78479e23d79e23679da3a79da1e79d7d5752bd6752bb36fc50a6fc4fc6fc2716fc2556fb4f66fb4e86fb3c06d67d46d67cd6b8a396b8a2b6b84eb6b84e46b7ce16b7cda6b7cd36b7cc56b7bab6a39106a38ed6a30f86a30dc ++
      wordBlock 24 40 0x969f88969f5e96922296921b96921496920d9692069691ff9691f89691729674cd9674b1966cbc966cb5962a2b962a089209cd9209bf91035691034f8e46348e461f8e17908e176d8e0f8d8e0f868e0f7f8e0f788e0f718e0f6a8e0f638e0e578dd4dc8dd4d58dc4eb8dc4dd8d33d18d33bc8b26ff8b26f1
theorem h5132_2 : d5132.checked b5132_2=true := by decide +kernel

def b5132_3 : List Nat := wordBlock 24 60 0xaad193aad170aac990aac989aac982aac97baac974aac96daac966a9edd4a9edbfa9a096a93685a9367ea933f3a933dea9268da92678a92671a9266aa89d70a72414a72406a6d933a6d92ca68e04a68df6a4fd35a4fd0ba4efcfa4efc8a4efc1a4efbaa4efb3a4efaca4efa5a3aa6fa3aa4ca3a257a3a23ba39a5ba39a4da39a38a39a31a35f15a29906a298ffa27456a27441a24dfea24df7a0677aa0676ca040259d59059d58e29ca2919ca27c9a1c759a1c4b ++
      wordBlock 24 40 0xb783aeb783a7b783a0b78399b78392b7838bb78384b661aeb66192b63c2ab63c0eb5cc08b5cbe5b53492b4c59ab4c593b358ffb358e3b3539cb35395b34b99b34b7db32ed0b32eb4b326bfb326b8b206b3b1f6adb1f6a6b1f5e5b1f5deb1f5d7b1f5c9b1f5acb1f597b11a1bb0f465b0a95dadbd59adbd52
theorem h5132_3 : d5132.checked b5132_3=true := by decide +kernel

def b5132_4 : List Nat := wordBlock 24 59 0xc79273c79265c78a77c78a70c7826dc78266c7478bc74784c7379ac7378cc5ecacc5df31c5df23c5df14c5deffc5def8c5def1c5de94c5de8dc499aec499a0c3dc30c34620c32100c1aefbc1a71cc1a70ec1a6f8c1a6dcc1a694c1a68dc1a686c1a678bf07afbf0793bec192bec184bebef9bebeddbeb17ebeb170be2930be2922be1bdfbe1bc3bd8f61bd69ddbd1e3fba86c1ba86b3ba8173ba816cba7969ba7962ba795bba794dba5b2cb793adb79398
theorem h5132_4 : d5132.checked b5132_4=true := by decide +kernel

def bad5132 : List Nat := ((b5132_0 ++ b5132_1) ++ (b5132_2 ++ (b5132_3 ++ b5132_4)))
theorem ok5132 : d5132.checked bad5132=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h5132_0 h5132_1) (PointBits.Chart.checked_append _ h5132_2 (PointBits.Chart.checked_append _ h5132_3 h5132_4)))

end Seven.GateBits.Sparsebeta1betaPlan302
