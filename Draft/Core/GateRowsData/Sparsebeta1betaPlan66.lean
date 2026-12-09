module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan66

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1083 : Array Nat := (wordBlock 8 60 0x81c381090000810981c3810981c300000000000000000000000000000000 ++
      wordBlock 8 60 0x81c3810981c3000081c3810981c381090000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d1083 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x9b0b9b900000000 ++
      wordBlock 2 60 0x9b909b9b0000000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1083_0 : List Nat := wordBlock 23 60 0x571286adcf5949de3a93bbd4c9aee9935cd326b6a64d6a4ac09095810d2b02025603e46a8c88b242904d2ca09a5741349e826935027351fb85d3f70b478039cde026197b3e32a0ba6516a8c57d018af9a2a6dac54db50a9b689536cc2a1632542c4ca8587150b0d26e938474a5475c480eb88f1d71143ae210671960ce32919c64c338c8c5e51a0911800fa4641f48bc38cde8719b70bf26e17e4c81caab830ae20501da07d63c0b46e80dca4 ++
      wordBlock 23 40 0x8d15c519d04632429c61e598991650e724a1ce46c33009861fab0a67e5edffb3da9297b3b1cf077b9d7838ba597e715dfce2bbe9c577c38aef470c522df87d1b9b3bb736716620d0ca986194daf3285f162b3acc5674586d4930da8d5ec25cbd84b57b094af61285e30bab7306d654a6ab93fd
theorem h1083_0 : d1083.checked b1083_0=true := by decide +kernel

def b1083_1 : List Nat := wordBlock 24 60 0x79542672819771c91d71c91771330f6e44c16e44b76d9b7e6c6e016c6df46b611d6994406873b76873b2674794658568658562655be6655bda63d89e63977660d4e760c94a609e6e603ed7603ed15ef3e95edc3e5de6975d50875d50815d1a0e5b57de5b224059e2f259e2ef5809f6578ab3547c3654065454064f53af3953184653183c514d9e50f59d50f59a4f55cd4f336d4e68a34e5f4e4d713d4d713a4c9d1e4c5cc44baf0d4b70fe49a2b949793249792d ++
      wordBlock 24 40 0x909d5e905db2905dae905dac905da88e83e28d649f8cd94c8c56788b2a5d8b2a57883c078770698679d7864ef686444385d087854dc3854db781d5a8813f9b813f987f3d1d7ee7587ed1e47ea70a7e514e7e51487c82ca7b0ddb7b0dd77b0dd17b0dce7a61c07a61bf7a61ba7a61b479543079542e79542b
theorem h1083_1 : d1083.checked b1083_1=true := by decide +kernel

def b1083_2 : List Nat := wordBlock 24 60 0xb432b7b3896db38968b27cdbb27cd8b0baabb0ae5db09b1daef87baef878aed8edadc00dadaccdadacc8ad364bad29fdad29f7ab548dab548aa9e5efa9e5eda9e5eca9e5eaa9b1eea9b1eda9b1e9a9b1e8a7da46a6c399a60348a577eaa2bf39a2bf35a2bf33a2bf2fa29ce3a29ce1a29cd9a29cd7a2131ba213159fa5719eed9a9e8eb59cc0399aeacd9aeac899289897dc5697667297666895a43895997e9584119497a6935f3d935f38909d64909d63909d5f ++
      wordBlock 24 40 0xd02adacfffffcfcbffcfcbf5cf6c21cf6c1ccd1e9bcb1b7ecb0f2fc8ee1cc85677c432e4c3f32dc3f32ac25088c1daa4c19aeec0ae84c078e6c016dfc016d9be8c71be5644be168fbe168abc89f9bc679dbc6798bb5dd9bb3b81b96608b86eecb86ee9b78183b6ad59b66cffb58139b55edeb55ed8b432bd
theorem h1083_2 : d1083.checked b1083_2=true := by decide +kernel

def b1083_3 : List Nat := wordBlock 24 18 0xe57003e55cc1e51120e1153fdfeb51dcb15cdc91d2dbceb0d96d4cd7abb9d3da17d3845fd3505bd35055d2ee4fd2ba4dd0b7cad0960f
theorem h1083_3 : d1083.checked b1083_3=true := by decide +kernel

def bad1083 : List Nat := ((b1083_0 ++ b1083_1) ++ (b1083_2 ++ b1083_3))
theorem ok1083 : d1083.checked bad1083=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1083_0 h1083_1) (PointBits.Chart.checked_append _ h1083_2 h1083_3))

end Seven.GateBits.Sparsebeta1betaPlan66
