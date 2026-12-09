module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan69

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1089 : Array Nat := (wordBlock 8 60 0x810981c300000000810981c3810981c300000000000000000000000000000000 ++
      wordBlock 8 60 0x8100000000000000000000000000000081c3810981c381090000810981c381090000818100000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d1089 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0xb900b9b900000000 ++
      wordBlock 2 60 0x800000009b9b0b9b0a00000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1089_0 : List Nat := wordBlock 22 60 0x68455d9dbbf646b3d763515a8d196a33c5a7a49662ec5763f55d8f7555bfd38a174b7a31294ed48fc9cfb9d03ee710fb7763d3a50eee25383d20d221d348868bd4f52e0054b553225c7d06f9951b941c6e0531769a85cd75172c6c5445a1502c0522d71057f440b450e557438aa50dd85c360a70c2b9c2f5770bb0682abca09d8c826b7a095828235e207d6481cab20679dc17e4f05789c13dff0473d40e75d031cd40b1c5 ++
      wordBlock 22 40 0xa71c6e9715ba36d3e8db42a35e968a5aa9e331278cbf990aea5f64f9350324738f8aa3aa19cea83450e0238f7e35fdf780f7de015f75b57d5f9df57dd7c893def76f7b60a1dcb4f76d77dd95b775807dcec6c727cbdc33fb70247dbf3af6f4e1db9def6c7e11b1378691bbda317f
theorem h1089_0 : d1089.checked b1089_0=true := by decide +kernel

def b1089_1 : List Nat := wordBlock 23 60 0x84cb7b00ad85f70ac3e5f57728a18e4e3d1c666f3776c46e01b8db82d1b604636a0646cd598d9ab19b330c364aa46c54f8d8a9d9b052a3568a86910e8d1208da094633f26467a478cec8519be3e335c54667858cc701190cf03206b4633448c440ad846a8b07a1b5fc816bf654d7d739afa3bb5eaea0badfad75699aead2e5d5312ba094d73bcdae77965a7ebab3d6ed67581acc023596ad6acce2d57ef8aa7135548b02a81dad4fe59a9d1d3 ++
      wordBlock 23 40 0xe5c407c8d13f762aeee44bdd72d7bacae3f505146a0a1ed1680997c25f2c2b3e3f8cfc5aec98279baf3e4edd90d5ba35db736a76dd73adaf83db43117617edac2fd854bc8aa88d4550194a93cddd14d9e9c0e913771b26228c4b6ebc969d292ae2024d15cc5f4cc884fc90f48b61833e429b55
theorem h1089_1 : d1089.checked b1089_1=true := by decide +kernel

def b1089_2 : List Nat := wordBlock 24 60 0x8a3e918a13b18a13ab89fe4189d36189d35b89127188c90188c8f5875041872561870ff186e51186104985afc5858e11852fbf8461f18421a083cbe183a101838b918360b1834b368321f5830c858301cd82ec5d81860e81853c818398815fc581334a80c9b580b44580b44280a98d80941d80941a8033a57fe9387fe9327e71757e1a1a7ddb657dbb407d45557d2fe57d252d7d0fbd7ca5287c4f627b83257b6db57b62fd7b4d8d79ea3c789f87781f8372e20f ++
      wordBlock 24 40 0x9705f696fb3e96d05e96c5a69543c6950e3394cbb29455c09417a6940cee93e20e93d75692eb8a92eb8492b5ec9288dd91c9879052f590309d8f047d8ee4558ea4058e79258cb9258cac3d8c76a58c567d8c410d8bccbf8bad2c8b72698b71978b6ff38b6ab18b17178ae17e8ad4a18aa9c18a94518a6971
theorem h1089_2 : d1089.checked b1089_2=true := by decide +kernel

def b1089_3 : List Nat := wordBlock 24 60 0xac8ad1ac75f8ac6912ac3e2eaa6826aa6821aa47f9a99c7ba95cc5a8c6b5a6834ba6792da66e75a5f88da5edd5a5d865a5b83da59815a577eda46b59a45f0ea40953a40949a3c8f9a35547a271fda1a7eba07bcb9ffb2b9fe5bb9f8ffb9f7a8b9ec4539eb99b9e8ebb9e84039c8aa59c2a299c16ef9b30a89b2fd69b2e329b20669b0a569a8a569a3d229a3d189a091499f44699e98e99beae99b3f698c82698bd6e98bd6998928e9887d69887d1979c06977086 ++
      wordBlock 24 40 0xdcf24adcf23edad9b7d37085d2ee4fd1386bd08235d00193cfcbfbcb7a5ccb465ecb4654c428c6c1daa4c0a466bf17cdbe56ddbe168dbca7f1bb5dd9b7ecb5b6cb51b57f05b55eddb41f77b3a8f6b2708ab0bc41b00f26af575aaf18a9aeec2aae381fade268adcc56ad6a52ad16b7acab90acaaf9aca962
theorem h1089_3 : d1089.checked b1089_3=true := by decide +kernel

def b1089_4 : List Nat := wordBlock 24 3 0xe5c5c3e5c5b6e263b3
theorem h1089_4 : d1089.checked b1089_4=true := by decide +kernel

def bad1089 : List Nat := ((b1089_0 ++ b1089_1) ++ (b1089_2 ++ (b1089_3 ++ b1089_4)))
theorem ok1089 : d1089.checked bad1089=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1089_0 h1089_1) (PointBits.Chart.checked_append _ h1089_2 (PointBits.Chart.checked_append _ h1089_3 h1089_4)))

end Seven.GateBits.Sparsebeta1betaPlan69
