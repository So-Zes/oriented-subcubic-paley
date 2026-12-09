module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan6

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes613 : Array Nat := (wordBlock 8 60 0xe147e165e100e100e100e100e165e100e165e100e165e165e165e165e147e165e147e165e100e100e100e100e165e100e165e100e165e165e165e165 ++
      wordBlock 8 4 0xe147e165).toArray
def d613 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .directed .zero (.low 5), .empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x746666464644447474666646464444 ++
      wordBlock 2 4 0x74).toArray.map (fun i => commands[i]!)⟩

def b613_0 : List Nat := wordBlock 24 60 0xb77ebebe0f19bdffc9bc0894be14a6be2022c1287ac145c6c04a44c084d5c1ac2dc52605c53d5dc62d34c7333dc738fbc8740ac7b319c7ab71c8c74ac5f48a9a0aad9a0c979a27c59a18139a19fd9c17e59d1e819d18c39d38eb9d3b3796f6d99a35f29c432a9c37ae9c527a9c54649d49c69d4aec9d5e729d51d09d52f697221e9758e29a785c9a757d9a98539a9ad09c85949c87e09c9d819c95a89c97f49d8c3097648897a9be97d21096e86496ee3196f114 ++
      wordBlock 24 40 0x93d3a967e3e96b1a966a1f3e6a59a56b6deb688848a15609a146b9a36343a353f3a48cb6a3cbc5a4cabaa4e4c2a8844daa8237a8a723a899eeabbafaabadc5aac65baafa09afb291b2e93eb2dc09b20141af0061b21340b2284db319dcb31cbbb056cdb6e0d5b6f676ba1782b95691b94ee9ba5d2eba5586
theorem h613_0 : d613.checked b613_0=true := by decide +kernel

def b613_1 : List Nat := wordBlock 24 60 0x7bca017bc2597fe4717fdcc980fd6e7c413a849cf9848dab869ae3839fc186b2a086c2b486c3da87b90b87ba3187c9e387d3a687c67184c80c84c52d84e80384ea8086eba986f56c86f53b86f78786f7b887dbe08712b5840f5884104d861c9087232c8829c8882abd8541358146a08bcb448bcb3d8cf4b28ce77d8f01ea8ef4b58a269e8e40f98f47968f3fee8c692689992991f2e591e39592f98192ea31931c57930f2294231996302e953b8f956f59956f3d ++
      wordBlock 24 40 0x72dee772e1336bc1a574146876210d7621a0763c3b76407176312179344e794f1a79510479771e787b9c78b62d78ae8679b52276bf2a78cc6278c0e678dbb278dd9c79dd8579e31279e24e79e43879e4cb74ced674cffc75d57276dc0e76dd3479efe272e7487c68437d6eb57f7bef7f6c9f80a57080a562
theorem h613_1 : d613.checked b613_1=true := by decide +kernel

def b613_2 : List Nat := wordBlock 23 49 0x17c9322e8e38a19ab92c4eaad5f6a5efc2728939a5b678ccbe9c93c92d27924abf1e15c1ed1b2613b5d0132ba02561e065bde0b992079b0c2a4e18548de245bbc9f3b9246d723ba2da714bbd17778263cf04d0ce2a62bc54ea37b5b0ef78c7def379c1ca438bc1bf1792ce30b9dc61fa78c020f29c1adf92b5bf2dd77e589efccfddf9abfc6f7879623ef2bebf
theorem h613_2 : d613.checked b613_2=true := by decide +kernel

def bad613 : List Nat := (b613_0 ++ (b613_1 ++ b613_2))
theorem ok613 : d613.checked bad613=true :=
  (PointBits.Chart.checked_append _ h613_0 (PointBits.Chart.checked_append _ h613_1 h613_2))

def codes615 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100 ++
      wordBlock 8 4 0xe100e100).toArray
def d615 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xaaaaaaaaaaaaaaa ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b615_0 : List Nat := wordBlock 24 60 0x86d66a86d82386e55886e67e84683c8bcb3d8f3fee930f22956f3d661b9b698036679b5ea15609a353f3a48cb6a48f33a899eeabbafaaafa09aafc55ade91db1f2e6b1f2b5b1f501b1f532b202fab202c9b20515b20546b6e0d5b6e2bfb95691ba5586bfa97cc19c4ac19b86c19d70c19e03c1b716c1b652c1b83cc1b8cfc4f286c5d92bc5d8c9c5dab3c5db15c5f953c5f8f1c5fadbc5fb3d9b114996f6d99828ba97221e9971c097648899f2b59bffc09d06dc ++
      wordBlock 24 30 0x6f73ff7187e96da3886dac256fb0a96fb19e6fb6676fbe0f6fbf0472d1b971f0c476407179458a75b5d675b8b578d41879ca6179d2fe79d39179db0879db9b7818997f6c9f80a56286c0f887d3a684d8cf85cecc85dd2786d544
theorem h615_0 : d615.checked b615_0=true := by decide +kernel

def bad615 : List Nat := b615_0
theorem ok615 : d615.checked bad615=true :=
  h615_0

def codes623 : Array Nat := (wordBlock 8 32 0xe100e100e100e1000000000000000000e100e100e100e100).toArray
def d623 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.run,.run,.mark,.run],[2,49,49,14,49],(wordBlock 1 32 0xaa00aa).toArray.map (fun i => commands[i]!)⟩

def b623_0 : List Nat := wordBlock 22 9 0x24b3c3aff356c142f9539ae53122c0c5fed890bc4b6530f79a
theorem h623_0 : d623.checked b623_0=true := by decide +kernel

def bad623 : List Nat := b623_0
theorem ok623 : d623.checked bad623=true :=
  h623_0

def codes625 : Array Nat := (wordBlock 8 60 0xe100e1000000e100e100e100000000000000e100000000000000e1000000e100e100e1000000e100e100e100000000000000e100000000000000e100 ++
      wordBlock 8 4 0xe100).toArray
def d625 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0xa2a02022a2a0202 ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b625_0 : List Nat := wordBlock 24 12 0x6cb493744b577c49dd7e0c0d838ba88995748c83c490738293749498950d99bee39a5d2f
theorem h625_0 : d625.checked b625_0=true := by decide +kernel

def bad625 : List Nat := b625_0
theorem ok625 : d625.checked bad625=true :=
  h625_0

def codes630 : Array Nat := (wordBlock 8 32 0xc100c100c100c1000000000000000000c100c100c100c100).toArray
def d630 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.mark,.run,.mark,.run],[2,14,49,14,49],(wordBlock 1 32 0xaa00aa).toArray.map (fun i => commands[i]!)⟩

def b630_0 : List Nat := wordBlock 20 9 0x82fba89b19984a0cc7ecd9b9be471db0121b3b85b2e4f
theorem h630_0 : d630.checked b630_0=true := by decide +kernel

def bad630 : List Nat := b630_0
theorem ok630 : d630.checked bad630=true :=
  h630_0

def codes631 : Array Nat := (wordBlock 8 60 0xe1000000e1000000e100e100e100e100e187e100e100e100e1870000e1000000e1000000e1000000e100e100e100e100e187e100e100e100e187 ++
      wordBlock 8 4 0xe100).toArray
def d631 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .directed .zero (.low 5), .empty]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0xa6a6a666646664a6a6a6a666646664 ++
      wordBlock 2 4 0xa6).toArray.map (fun i => commands[i]!)⟩

def b631_0 : List Nat := wordBlock 24 60 0x6f1e0b6f21ae7179ee72775c727cb86fc33d6fb3267497ea758bc475989776395c763c0a77287079375e79421676e44b76c4247f14937f1c9d82f75082fe3484452184528784a6be8630a886b8c086bb6e8513a58556a58cfd4f8d0ab59582f29585a065892e65f48d66de146a296a6aefb36b9de39f166fa27536a76112aa0461aeacbcb1e550b1f812b45e10b9a47dbc1fbdc11ae3c15329c2e2a2c8d1d3c8f7579759ce97d54698def19a9e719ad8d59acb9f ++
      wordBlock 24 6 0xa8e631100ce1e69236da4376dac416e661a
theorem h631_0 : d631.checked b631_0=true := by decide +kernel

def bad631 : List Nat := b631_0
theorem ok631 : d631.checked bad631=true :=
  h631_0

def codes633 : Array Nat := (wordBlock 8 60 0xe100e10000000000e187e187e169e100e187e187e169e100e100e10000000000e100e10000000000e187e187e169e100e187e187e169e100 ++
      wordBlock 8 4 0xe100e100).toArray
def d633 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 3) (.high 3), .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x4400776477644400440077647764 ++
      wordBlock 2 4 0x44).toArray.map (fun i => commands[i]!)⟩

def b633_0 : List Nat := wordBlock 24 60 0xa4ca27ab84ffadc335ae6182aeacbcb23c02b23eb0b8faafbbb45ebc1fbdbd84b9bfb4f7bfbd01c2e2a2c43788c56159c66f6fc67cd598d15b999ab49a410b972c119709399746de9b59d79b61e19b648f9b673d9bcaf59bcda39bd0519bd5ad9c3c439c4fc99c653c9c67ea9c6a989c49a99c5d329cae889cb1369cb3e49cb9409d667b9d30e19d231b9d25c99d38eb9d3b999d2b859dd7079d912b9ddc639db98e9d99359de46d9dd4599a9e719ad8d59acb9f ++
      wordBlock 24 40 0x77e64f77e8fd77eb2b77ee59786d0d786dd178ea6578ea6879ad4979b48f79a29176dca176f18176f6dd82a843829026839724840fe8841aa38599f78599f88642d7864ae18627c687216c8723bc87266a872918872e748791cd879dab878f1f8826b888369b8538c98515c38540d365892e65f48d66de14
theorem h633_0 : d633.checked b633_0=true := by decide +kernel

def b633_1 : List Nat := wordBlock 23 41 0x1ad267544616c831564bcac4d9c7ab22fcb6b9c2f04e05e1c545d96ee5b6ef0f6df386e019ddc83dfc110ff823b8f04c49e09defc14697867d4f0cfabe250c9c4b01f89184719b9ee33c99c76217929c8f25de7df11b3be2e1f7e464f3cd96e7c613d14457b2cdbf65f11eee507dd93dfbbff4f7e3a1
theorem h633_1 : d633.checked b633_1=true := by decide +kernel

def bad633 : List Nat := (b633_0 ++ b633_1)
theorem ok633 : d633.checked bad633=true :=
  (PointBits.Chart.checked_append _ h633_0 h633_1)

def codes639 : Array Nat := (wordBlock 8 32 0xe100e100e100e1000000000000000000e100e100e100e100).toArray
def d639 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.run,.run,.mark,.run],[2,49,49,14,49],(wordBlock 1 32 0xaa00aa).toArray.map (fun i => commands[i]!)⟩

def b639_0 : List Nat := wordBlock 22 12 0x93062e4c439afbf46bf27f941162509b4bf2706fcf1db53922d5900c395af0f023
theorem h639_0 : d639.checked b639_0=true := by decide +kernel

def bad639 : List Nat := b639_0
theorem ok639 : d639.checked bad639=true :=
  h639_0

def codes658 : Array Nat := (wordBlock 8 32 0xc100000000000000c100000000000000c100000000000000c100).toArray
def d658 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.run],[2,14,14,49,49],(wordBlock 1 32 0x2020202).toArray.map (fun i => commands[i]!)⟩

def b658_0 : List Nat := wordBlock 20 3 0x7ca4685ce794885
theorem h658_0 : d658.checked b658_0=true := by decide +kernel

def bad658 : List Nat := b658_0
theorem ok658 : d658.checked bad658=true :=
  h658_0

end Seven.GateBits.Sparsealpha1betaRevPlan6
