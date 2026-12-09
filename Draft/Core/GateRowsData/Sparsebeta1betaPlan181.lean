module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan181

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3030 : Array Nat := (wordBlock 8 60 0xa1c3a12d00c3000b00c3000bc3c32d2dc3c32d2d00a100a100a100a10000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xa1a10000a1a100000000000000000000000000000000000000000000000000000000000000000000000000000000a1c3a12d ++
      wordBlock 8 8 0x6500000065).toArray
def d3030 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 5) (.low 1), .directed (.low 1) (.low 5), .directed (.low 4) .zero, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x2ca0c40c46d26d2041041000000000000000000000000 ++
      wordBlock 3 60 0x90090000000000000000000000000000002ca ++
      wordBlock 3 8 0x5005).toArray.map (fun i => commands[i]!)⟩

def b3030_0 : List Nat := wordBlock 24 60 0x524b904dc9b44db5dc4dae344d941c4d1cbc4b38084a500c4a4c38496ef4493e1d4712e046e765418fd44124a43ec8903d7ea93d7e9a3d6d083cd6f83bc7f03bc6683bc41c3bc0483531353405d9333c96320bde2f4d062f176e2de6b62c42392b1619296ba5294b7d28c3f9270d6e27035126ff7d26cd1e259c6625761e257186209e69201c41201b7d2017a92013111f0d6c1f0d3f1edc391c660e17ad3213880a125b3f0e36170bd16e0b3dba07ac4605ebc7 ++
      wordBlock 24 40 0x878ce17e64077e23b77d8b5b7a69bf7a41ad7a3d1579fe8f7966337914c97790df778e9376f3a976f09976ec0176e9b57646ef7646a47628c574fca56e1a576d81fb6c55db6bc4636bc2176bbfcb6bbd7f6b29bb6a670a6976db69724367b4ab67b0135ad7bd5ad5715a37bc57428855e0c8541e98528be0
theorem h3030_0 : d3030.checked b3030_0=true := by decide +kernel

def b3030_1 : List Nat := wordBlock 25 60 0x8082123e08e29e7fcc4f148307883f03c1be11da9bd0ed219676715c3b12971d76824ea750875395e3346f9598e42acbf3b665b1e332a9de5944d62bb566f5d627bae8bb9d745c46ba2b135d1527ae650fd71fc5eb5133c5a87522cebc8d641d66b20adf58bc51ac5d33d5f71b0adee3c5614dc2abf66155f820aaf9c4557af82a73691526f28a8a184503d99a81dd7d357a609abae44cf1d02664441331d8892819e48f8d723ae15d1c3ff68dcaf646994d22ce13515447a87c279 ++
      wordBlock 25 40 0x971d79cb6a5ee5b2f352d136b968953cb43e5e5a1da72cafb0963c61cafb49a57c5672bccfe95a2bd4a6134a5301fd24f3379277b1c91749e48b2a7231fea914ee148a73fa45325522949290aedd47b9e3e3209c317d4298a8aa8c537ee6275e030e52ef866adcc332092192ad30b64b1859f34c2ce746145b8f019c80
theorem h3030_1 : d3030.checked b3030_1=true := by decide +kernel

def b3030_2 : List Nat := wordBlock 26 60 0x63c00e98e7f72639a8a98e3f22626a5b989a1c662441398085d66020e297f59b65fd5da979609a5e32a2977bb825dee7e977b7ae5decf697124c75c403cd709bd85c1ab8d70037c5bfe5ad6ed75c5b917916e43985b905316e3f005b6acf16d8b1f5b5561d6bf85c5afcf116a362c5a8c651600a5358016ed5edd6f572f13d5cb93f572d29d5cb25b56fc5ad5ac54b54e8311504b35540bec150159d53dee714db98953346354ccdb952fc1d549946151cc53144115550e9895414a114bc19a12ec3ba ++
      wordBlock 26 40 0x90034723e2dfe8f1af3a2dd5a88b000d22ad4d889281fa240d7e849f9ea1085f783870620ad6838027c520009047f21ab9fc0c677e8bfd9ec507c7a585a1e2e101773fe81d3b03c7494d3dc92d11705b2a9c0be066e79f89a5dafa678bf699872c7647c97991d45a64318f990c4b664309a990be9664131dd90122a63ed06d8f964a
theorem h3030_2 : d3030.checked b3030_2=true := by decide +kernel

def b3030_3 : List Nat := wordBlock 26 39 0x314fffbc4e793b0520a3bfa37a2e24f54b873a32dff89cb7e0486d631bdb22a532b7b467a9cd3d6a0b15ba7ec0b69ee4b8a76e572836a209fcf28a7ea9a29f8ec4a7dbaac9de805a75dde69ce0cf672ed2d9aae4e6698d1997cd2965e8a119784a5a5d7f9697319665c4591937fff24cd3dc91728be45372f9133f8e41d0d4
theorem h3030_3 : d3030.checked b3030_3=true := by decide +kernel

def bad3030 : List Nat := ((b3030_0 ++ b3030_1) ++ (b3030_2 ++ b3030_3))
theorem ok3030 : d3030.checked bad3030=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h3030_0 h3030_1) (PointBits.Chart.checked_append _ h3030_2 h3030_3))

def codes3033 : Array Nat := (wordBlock 8 60 0xa3000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0x0 ++
      wordBlock 8 8 0x0).toArray
def d3033 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x2100000000000000000000000000 ++
      wordBlock 2 60 0x0 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b3033_0 : List Nat := wordBlock 23 12 0xe025dda48432fd96e56d2cf9d958f218529aff85ae6bc83e8a761ae9fc2b6ad04eef6
theorem h3033_0 : d3033.checked b3033_0=true := by decide +kernel

def bad3033 : List Nat := b3033_0
theorem ok3033 : d3033.checked bad3033=true :=
  h3033_0

end Seven.GateBits.Sparsebeta1betaPlan181
