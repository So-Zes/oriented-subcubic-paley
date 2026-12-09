module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan157

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2953 : Array Nat := (wordBlock 8 60 0xa3a32b2b00000000a3a32b2b00a3002ba3a32b2b00a3002ba3a32b2b00a3000000a300000000000000000000000000000000000000000000a300a300 ++
      wordBlock 8 60 0x2b00000000000000000000000000000000000000000000000000000000000000000000000000000000a3a32b2b ++
      wordBlock 8 8 0x0).toArray
def d2953 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.low 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x5a005a125a125a1010000000000044 ++
      wordBlock 2 60 0x2000000000000000000005a ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2953_0 : List Nat := wordBlock 23 60 0x65031ec8841d8e91db1cdc6639526c7089d8962d31153060f388b910a95c84e2b2afa564394aa12114c896298d97531928a5d9814412ba86ff750d8469d031d39859a1673742c6c685256d07e03a037ef402b087beeecf2d1c1c8d50390b506d1888ca1ed992f2f3228c6643340c8599987d8030f1d05f8230bed9816741c21e530437ac086d0c10a91820b19c40cd287abc70e9cbe1d2a2c2328484600f08b87610ff9c0b0cb80c4fd0115c3 ++
      wordBlock 23 40 0xa0871340ef865b2e5cb584894e1bb29bbbe53374ca5f41944d3326e9b24aae0494360927f192050c24020e42bc8e85163508ea8211b66421cc4843739073dc20cb0940e8ed80f112ff7da5f96d0beade27ac172f56445e6f5cbcda21772964ee2e09c9db9b8437c6f54b8de7b1da54d634a514
theorem h2953_0 : d2953.checked b2953_0=true := by decide +kernel

def b2953_1 : List Nat := wordBlock 24 60 0x9395eb92e10290a4528e06a88e06598d1ff28d0a828d04628cea5a8cb4c28cad538c24478c23ba8ac8a0874f08874b3486974885d1b085d1238341a67f16357d44b57d401d7c5b5a7c5ab572bc567220ea6d37c26b38526b33ba6b1d866a13c068d78c631fac630b0062f03462e7046259516254b961bc5d61b70160acf2604fed5d08b05ced485ad0525ace695aba815ab5e95a84e95a0f3758728b53555352a5ff529e575295eb51ff9951da155177af50fe59 ++
      wordBlock 24 40 0xb70e9cb70e60b709bab6e992b52ca8aeda11ad989eacf7e1abbc2baa52bba9f927a70ad7a6dff7a6ce5ba69fa7a67f7fa5d4d3a56383a5632da4c2d4a4c291a3de84a2e5b0a251489eb7789e70449e6ffa9d2ee69d2e609d09109cfe589cd5c49cc8c09c88709a27539703299700dd95deb194593f94588e
theorem h2953_1 : d2953.checked b2953_1=true := by decide +kernel

def b2953_2 : List Nat := wordBlock 24 49 0xe3f86ee1948ae190b6e0dccae05e9ee0176add71bcd8aa4fd8a803d785d7d68924d60018d4a471d48828d24b78cfad81cec718ceb1a8ceab88ce9180ce6b9dce6b8ece6b70ce5be8cc8fefc8f206c72086c71beec6a897c63747c4e871c4b248c3b974be0225bddcd4bdd21cbda988bd9c84bd6133bd60f7bd60e8bd5c34bafabcbabcceba633ab774eab74a0ab7386eb70eba
theorem h2953_2 : d2953.checked b2953_2=true := by decide +kernel

def bad2953 : List Nat := (b2953_0 ++ (b2953_1 ++ b2953_2))
theorem ok2953 : d2953.checked bad2953=true :=
  (PointBits.Chart.checked_append _ h2953_0 (PointBits.Chart.checked_append _ h2953_1 h2953_2))

end Seven.GateBits.Sparsebeta1betaPlan157
