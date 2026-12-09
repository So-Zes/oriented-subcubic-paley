module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan283

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes4540 : Array Nat := (wordBlock 8 60 0xe3000000e30000000000000000000000e3000000e30000000000000000000000e3000000e30000000000000000000000e3000000e30000 ++
      wordBlock 8 4 0x0).toArray
def d4540 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0x44004400440044 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4540_0 : List Nat := wordBlock 23 12 0xc1436b63655e4c9ce392c79725398e27f29c4de1b8106e6f077ede0995b7adb366d0e
theorem h4540_0 : d4540.checked b4540_0=true := by decide +kernel

def bad4540 : List Nat := b4540_0
theorem ok4540 : d4540.checked bad4540=true :=
  h4540_0

def codes4546 : Array Nat := (wordBlock 8 60 0xe3000000e3000900e3000000e3000000e3000000e3000900e3000000e3000000e3000000e3000900e3000000e3000000e3000000e3000900e30000 ++
      wordBlock 8 4 0xe30000).toArray
def d4546 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 4) .zero]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x101210101012101010121010101210 ++
      wordBlock 2 4 0x10).toArray.map (fun i => commands[i]!)⟩

def b4546_0 : List Nat := wordBlock 23 45 0x63c449bda4457ad7fef4cee5e7db9b7216f62899ec4c83587382b0d4435058328a29bcec0bc91a2b52289d6443294873908a3c13071235fc4dfba29bc72c424e4f239c94e6390448719d5ee31539c4fe53896696fc05edf35b5bc132b76fa36b3d70d5bf4da8bb1b4fb40691816d048859ecedb367f765f6e28a212c987dd0b536e
theorem h4546_0 : d4546.checked b4546_0=true := by decide +kernel

def bad4546 : List Nat := b4546_0
theorem ok4546 : d4546.checked bad4546=true :=
  h4546_0

def codes4548 : Array Nat := (wordBlock 8 60 0x81e3000981e3000900e3000000e3000081e3000981e3000900e3000000e3000081e3000981e3000900e3000000e3000081e3000981e3000900e30000 ++
      wordBlock 8 4 0xe30000).toArray
def d4548 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 4) .zero, .directed .zero (.high 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0xd2d21010d2d21010d2d21010d2d210 ++
      wordBlock 2 4 0x10).toArray.map (fun i => commands[i]!)⟩

def b4548_0 : List Nat := wordBlock 24 60 0xc68ff0c06e5eb7ccf1b3cb30b3c72bb09ed7aae410a570e6a56a33a2a8179e43c19e3bb763c43a62ef0f5eee1a5e18475d3a675b90995954755766f74ec0b14e72424a8a1049f9a6396211393c8d3929cb39044738cead38c54c389fc838966737e03237cd70378268376fa634cc5e34b99c346e94345bd233ada133a440337ebc33755b333a693314e533022332dc9f2d961924cde622884e22884b1e8769170cb7130fba130fb81130350b536e0b536d0a8948
theorem h4548_0 : d4548.checked b4548_0=true := by decide +kernel

def bad4548 : List Nat := b4548_0
theorem ok4548 : d4548.checked bad4548=true :=
  h4548_0

def codes4564 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e3000000e30000 ++
      wordBlock 8 4 0xe30000).toArray
def d4564 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0x444444444444444 ++
      wordBlock 1 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b4564_0 : List Nat := wordBlock 23 60 0x86eff909c5821112bc20f9583891b06c72e0a179bf5ada7df75cfb5e31e652a3c4706775f98edbd45d2c50ba4f40745378e8816dcb109393c8e725398e466e1c822438ceaf718a9ce27f29c4b34b8764170b6ece04c71bf017b7cd6d6f04cadde96dbb7d1b75ce16dee1adb05ddb3484b5badb6ac4dad53ea5a74eab4cc5b6988a2d27b35a4605b4668768820ccfe2b19e2e0b3b2ff675b46cd9fdd9aa9ab33a6a6654accc83d597db8b2f210 ++
      wordBlock 23 40 0xb73431667b7ecc1c0593720b205bb63fb6ec55e4588644b0e7056137fabd69156790caafcb3559ec29eee35253dca411ab45f5f68abfcd14537a23f674327ca821054ed37e9ca0612b741655323ca4f379397cf2673f64cdd3c8b5379157ad22194a43e78c828888f32211e49b2280f3441771
theorem h4564_0 : d4564.checked b4564_0=true := by decide +kernel

def b4564_1 : List Nat := wordBlock 23 14 0x31f4e6e2e331c1a13b82d1df058e5df5a67be4d117b6e0ef6460de7db9bcd5ef78ffc6ee112dd2402
theorem h4564_1 : d4564.checked b4564_1=true := by decide +kernel

def bad4564 : List Nat := (b4564_0 ++ b4564_1)
theorem ok4564 : d4564.checked bad4564=true :=
  (PointBits.Chart.checked_append _ h4564_0 h4564_1)

def codes4566 : Array Nat := (wordBlock 8 60 0xe300000000000000e300000000000000e300000000000000e300000000000000e300000000000000e300000000000000e3000000000000 ++
      wordBlock 8 4 0xe30000).toArray
def d4566 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0x40404040404040 ++
      wordBlock 1 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b4566_0 : List Nat := wordBlock 23 12 0xc376276c304e6dbb6b929c9713f96e04c71c078b3782676df37cdbdc35b352f366909
theorem h4566_0 : d4566.checked b4566_0=true := by decide +kernel

def bad4566 : List Nat := b4566_0
theorem ok4566 : d4566.checked bad4566=true :=
  h4566_0

def codes4572 : Array Nat := (wordBlock 8 60 0xe3000081e3000000e3000000e3000000e3000081e3000000e3000000e3000000e3000081e3000000e3000000e3000000e3000081e3000000e30000 ++
      wordBlock 8 4 0xe30000).toArray
def d4572 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.high 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x109010101090101010901010109010 ++
      wordBlock 2 4 0x10).toArray.map (fun i => commands[i]!)⟩

def b4572_0 : List Nat := wordBlock 24 45 0xb720aba8c661a1993c62e33161594760782f5fcf5d5e45735d24025a102e58d14c577fa856fc5a5567b051a3014e50304bbfaa4a35c049838d492f2447926c43bf033ed78c3b26f73957593919b838b93d387641385b7638131c37beb3377a5b375ce136f70d36c17736690935626d34e9d534668733f8ac33553532f21032ac63329da7329195
theorem h4572_0 : d4572.checked b4572_0=true := by decide +kernel

def bad4572 : List Nat := b4572_0
theorem ok4572 : d4572.checked bad4572=true :=
  h4572_0

def codes4622 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000e3e30000e3e30000e3e30000e3e30000e3000000e3000000e3000000e3000000e3e30000e3e30000e3e30000e3e30000 ++
      wordBlock 8 4 0xe3000000).toArray
def d4622 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0x888cccc8888cccc ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b4622_0 : List Nat := wordBlock 24 30 0xc2229fbb217dba1920b9e636b9e510b9d8d0b9d7aab8fc21ad0dd5ab7ba8a8e6eba8e501a8d6d7a8d4eda88673a3cd80a37a6ea37979a37264a3716fa1a79b608e016073355c6e8e5c5e7a50267d4d12d64cf2ae44d5b33b9f8d
theorem h4622_0 : d4622.checked b4622_0=true := by decide +kernel

def bad4622 : List Nat := b4622_0
theorem ok4622 : d4622.checked bad4622=true :=
  h4622_0

def codes4628 : Array Nat := (wordBlock 8 60 0xe3000000e30000a1e3a100a1e3a100a1000000a1000000000000000000000000e3000000e30000a1e3a100a1e3a100a1000000a1000000 ++
      wordBlock 8 4 0x0).toArray
def d4628 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x2020646440400000202064644040 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4628_0 : List Nat := wordBlock 24 60 0xaba688aba3daab9bd0aab80aaaaaa4aaa29aaa9d3ea99bfea8aad2a89d6ca89562a89006a78ec6a6882aa596fea58998a5818ea57c32a465afa46301a45849a4559ba35f13a35c65a351ada34effa24b11a17a0da15489a151dba14f2da149d1a14475a141c7a139bda13461a03dd99f373d9e3e079e3b599e30a19e2df39da2799c305e9a412f88429b76f2a0715daf618f1b5f9f445d6b705aa3d6575578563ad749fc56497eee47d85536bf2c34944633f96f ++
      wordBlock 24 40 0xb9548fb94c85b9447bb93f1fb93c71b8eebbb83ddfb74f61b74757b73f4db73743b630a7b52a0bb43b8db43383b42b79b4236fb31cccb2d781b21630b1d0e5b10f94b0ca49b008f8afc3adaf025caecd25aec26daebd11aeb259adfbc0adb675acf524acafd9ac01a4abbea6abb69cabb3eeabb140aba936
theorem h4628_0 : d4628.checked b4628_0=true := by decide +kernel

def b4628_1 : List Nat := wordBlock 24 41 0xc8a7adc83fc0c7a111c73924c6a7dbc6a52dc69a75c697c7c63288c593d9c52becc48d3dc42550c386a1c31eb4c28005c21818c13417c11175c02d7bc00ad9bf26dfbf043dbe2043bdfda1bd19a7bcf705bc130bbbf873bbf317bbf069bbeb0dbb0c6fbae9cdba6335ba5b2bba5321ba4b17b95f47b95c99b959eb
theorem h4628_1 : d4628.checked b4628_1=true := by decide +kernel

def bad4628 : List Nat := (b4628_0 ++ b4628_1)
theorem ok4628 : d4628.checked bad4628=true :=
  (PointBits.Chart.checked_append _ h4628_0 h4628_1)

def codes4630 : Array Nat := (wordBlock 8 60 0xe300000000000000e3000b00e3000000e3000b00e3000000a100000000000000a100000000e300000000a100a1a1000000000000a1000000 ++
      wordBlock 8 60 0xe300000000000000e3000b00e3000000e3000b00e3000000a100000000000000a100000000e300000000a100a1a1000000000000a1000000e3000000 ++
      wordBlock 8 8 0xe300000000000000).toArray
def d4630 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x80008c808c804000402004500040 ++
      wordBlock 2 60 0x80008c808c80400040200450004080 ++
      wordBlock 2 8 0x8000).toArray.map (fun i => commands[i]!)⟩

def b4630_0 : List Nat := wordBlock 26 60 0xa35dbf28c95e4a0fc67a819fe0a049eb2805309a011a527dcaeb9efb6467be11c9ede89a7b74689ead40a7a43b29e8177672e8159c9dac2722c819bb43866e14359b7bf266cbb539b12b1e6bd9af98ebfde63aff497dbf465f6fcf9774ee65dd3b896c687a4d1e8c8f0ae2e30b0e9874f4b213ac6f7f938b5f6cda977d7ed1da1497701c681bdcca868610e1a183e26860edd76dd2756a52693ddb834f1dd713c7739483f3ad03f8cb40d432d0350c439e2af4e6bce539af340caf72732b4698ca869d ++
      wordBlock 26 40 0xb9d4f36dc4d53b606be2d81819b5f2c96d7c753b5cd462d67922b5940aed3f630b4d00a6d2cf9db4b2f2ed20c61b33c066bfa1d4aed8786b76457ad84ad2b45179acf00c6b12d08ac4b406b059d6abe790a9e58f7a712cb29ab3dda6aad029a8b7aa6a100a9957b6a64c98e98c94aa6268ce97bb36a5c1c6a96ffa2a39b2c68e6c9c
theorem h4630_0 : d4630.checked b4630_0=true := by decide +kernel

def b4630_1 : List Nat := wordBlock 26 17 0x320f0dfc4e5dff118d26c3fc1f30c6cafc30f7e70b1799bff4006f380b1bccdd96f27334bc35a16ee5e82bb4c97ee83e88ba0f996e7c459
theorem h4630_1 : d4630.checked b4630_1=true := by decide +kernel

def bad4630 : List Nat := (b4630_0 ++ b4630_1)
theorem ok4630 : d4630.checked bad4630=true :=
  (PointBits.Chart.checked_append _ h4630_0 h4630_1)

end Seven.GateBits.Sparsebeta1betaPlan283
