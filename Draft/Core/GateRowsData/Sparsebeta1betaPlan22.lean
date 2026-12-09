module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan22

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes384 : Array Nat := (wordBlock 8 60 0xa9000000a9000000a900000000000000000000000000000000c147c10dc147c10dc147c10dc147c10d00000000000000000000000000000000 ++
      wordBlock 8 4 0xa9).toArray
def d384 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.low 2) (.high 2), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 3 60 0x40040040000000000004d14d14d14d1000000000000 ++
      wordBlock 3 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b384_0 : List Nat := wordBlock 22 60 0x7c99b9f104a7af3bdd79b474810dcdd8e7354edc6d026f43adaca4f670ecd8bd1761c83d82f73601e297b67b5c03b96e0cb5b82f16db6a5aed1d6bb385abf7d5a94351391943e4750f8e1392b24e0acd382a44c2cf91941640f1ad00e523e996cf40913a9718e804239c698e54b738e7d4e39c835ce7cd58dd3562c0c615e313928c03422ec5bca091e1f59887a32b1d2fdc740521c68286a97e1891585fed20fb77c3a2d7 ++
      wordBlock 22 40 0xc11fbafe3cbbec77af5786bd054ae3ab6b75a4edbbd1b6eeced8b8bb5c326d70abb4d06ac2d7eac9b8aa312ea4aa4a8acf2a2744689ce4a0f19a82c85a0b162823f69d6d3a71d5a985afa5f13a94f22a5289294408a409868bf38e061ee8107a6041cb7fc589fd15d7f44fdf4bf2
theorem h384_0 : d384.checked b384_0=true := by decide +kernel

def b384_1 : List Nat := wordBlock 24 60 0x851ad2844a92841436837e26830d9a8206fe8197dd814cd581316d81245e8075d9802ad17d09ee7c73de7b73457b4dc17b223a7ae4417a057578fed977f83d76f1a175eb0574e469749961747c4973ddcd7312de72ed5a725d4d7156b1709ca5705015702a916f49796e42dd6d3c416c63bd6c35a56bcdad6ba8296b9c856b2bf96b03826aa18d6a7c096a6d726a4ae168603a68182568153267d8c1608bbf5c64224fb1734d11e6410d9e39a8ee314e8a3079db ++
      wordBlock 24 29 0xc7edf2c36771be916dbdb9adb30709b137069585fd957ffa950f6e947f619459dd9372c292590d920e0591b6959013e68f12898d2a2e8cb9a28ca12d8c24398c0b1d8bfeb589fde589b2dd895b6d882ea687280a86216e
theorem h384_1 : d384.checked b384_1=true := by decide +kernel

def bad384 : List Nat := (b384_0 ++ b384_1)
theorem ok384 : d384.checked bad384=true :=
  (PointBits.Chart.checked_append _ h384_0 h384_1)

end Seven.GateBits.Sparsebeta1betaPlan22
