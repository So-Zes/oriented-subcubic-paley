module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan3

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes389 : Array Nat := (wordBlock 8 60 0xe100e10000000000e100e10000000000e100e10000000000e100e100 ++
      wordBlock 8 4 0x0).toArray
def d389 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 1 60 0xa0a0a0a ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b389_0 : List Nat := wordBlock 24 6 0x91c867bede36a46599b4acf58c3b317f901e
theorem h389_0 : d389.checked b389_0=true := by decide +kernel

def bad389 : List Nat := b389_0
theorem ok389 : d389.checked bad389=true :=
  h389_0

def codes390 : Array Nat := (wordBlock 8 60 0x87000000000000008700000000000000000000000000000000000000c1000000c1000000c1000000c100 ++
      wordBlock 8 4 0x0).toArray
def d390 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x800080000000004040404 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b390_0 : List Nat := wordBlock 22 9 0x1f5a3e7b9ff60ba6b8742160f15f8aba1e5bb7193fb3a66b84
theorem h390_0 : d390.checked b390_0=true := by decide +kernel

def bad390 : List Nat := b390_0
theorem ok390 : d390.checked bad390=true :=
  h390_0

def codes391 : Array Nat := (wordBlock 8 60 0xe10000000000e10000000000e1000000e10000000000e1000000e1000000e100e100e1000000e100e100e1000000e100e100e1000000e100e100 ++
      wordBlock 8 60 0xa900000000000000a98b000000000000a900000000008ba90000000000000fa90000000000008ba90000000000000fa90000000000000000e100 ++
      wordBlock 8 8 0xa98b00000000).toArray
def d391 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 4) (.low 4), .directed (.low 6) .zero, .directed (.low 4) (.high 4)]
  ⟨[.tip,.mark,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x8000200008008000200200208200208200208200208 ++
      wordBlock 3 60 0x10000014000010000880000680000880000680000008 ++
      wordBlock 3 8 0x14000).toArray.map (fun i => commands[i]!)⟩

def b391_0 : List Nat := wordBlock 26 60 0xbb3ea36ecf6b7bb9d0e6eea927bbab93aeeb906bbaf98aee9e3abd4ae5eff2202c05eb9f06747ac19d1f7067541c19d80b067605c19de37073a8bbe50eeef94607bebe1defaf87abebe1f6faf880c412f77104c69c42af6b0fca6ec3f6d1711908ec46a15f11b2f1c46f6a711c305c468b7713f5b5c67e8c71a1d5dc726a2b1c9cd1c72735b1c9d95c72766b1c9e5ec77cedf1602edc5811d717cffdc5f3fff17d002c5f401e5e191797574f65ed6e997f5d565f669f985367664557a98dd03a653a2e ++
      wordBlock 26 40 0x66f4b71a1f942687cf95a1faca6895b0da241566895e1da270176899575a27327ad80a16b64099ad9037eb584cead6473eb6fc2dadc0662b706e5adc3106b6ec19adde336b79206b07507ac976f9b2b166ecac5a1b2b1996cac729b2b22aecac8b1b2dc43abfc6e6aff1eaac143afb050ec2c143b4b050ed6edb667bb75fbaedd842
theorem h391_0 : d391.checked b391_0=true := by decide +kernel

def b391_1 : List Nat := wordBlock 26 59 0x6c15732a61fb0c8c1fd3e5d0a0fac5da3eb0b291a705947869651e199553844b555652d5558e95b179196cd6d8db380f56cc40fdb4f73d6dffc69b71dae6e38f39b90dd96ec6625c1328b739ef1dcdbfed73ce665cf6832742a1c9d384ee751b419d4b82a74f5af9d59cde77f593df278f97f67be1fe0bb07f83e1207579f81fb79e07320d822aee609ac25824edbe0aa44582c89b60e057b84b61861d233a89da7a63b59a58f054e63c15fd909a23a59b62796a53ce5a973f6588d2d98151b
theorem h391_1 : d391.checked b391_1=true := by decide +kernel

def bad391 : List Nat := (b391_0 ++ b391_1)
theorem ok391 : d391.checked bad391=true :=
  (PointBits.Chart.checked_append _ h391_0 h391_1)

def codes393 : Array Nat := (wordBlock 8 60 0x43004300430043004300430043004300e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100 ++
      wordBlock 8 4 0x0).toArray
def d393 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0x888888884444444444444444 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b393_0 : List Nat := wordBlock 24 60 0xb057bbbd9dafbce1d5be5b816830517901f7944bb694b762952b97951ccb952ccb9592c795bc9db0ff65b08eafb275adbf6f21c04017c0406bc0a85fc0d2356aa705791cc695d5d6b285a5b29a5fb28049b2a143b298d78b497a98c47a97e30e99a92eb4c7cdb608d4b64497b644ddb6623ec3b4c5c3e4cdc4655cc4a05bc4a576c4a2edc4bec66e9396a859cfb6b657c50bc5c515f1c4f655c506a1c5152d8db1cd9c08369bfb169bffca9bf05e9bfcbac723ed ++
      wordBlock 24 12 0x91fe1e92ea1892ea429345e9939eaba1a175aef68daf3119afa106afa1a0afac31affef9
theorem h393_0 : d393.checked b393_0=true := by decide +kernel

def bad393 : List Nat := b393_0
theorem ok393 : d393.checked bad393=true :=
  h393_0

def codes397 : Array Nat := (wordBlock 8 60 0x65000000650000006500000065000000000000000000000000000000000000000000e1000000e1000000e1000000e100 ++
      wordBlock 8 4 0x0).toArray
def d397 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x808080800000000004040404 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b397_0 : List Nat := wordBlock 24 15 0x704737704a476fe3156fe3d974d87274d936740bf8740fcc8422278423af836aad836cf9af3d3dbcbc9bc67d5c
theorem h397_0 : d397.checked b397_0=true := by decide +kernel

def bad397 : List Nat := b397_0
theorem ok397 : d397.checked bad397=true :=
  h397_0

def codes399 : Array Nat := (wordBlock 8 60 0x65006500650065006500650065006500000000000000000000000000000000000000e1470000e1470000e1470000e147 ++
      wordBlock 8 4 0x0).toArray
def d399 : Chart :=
  let commands : Array Action := #[.directed (.low 2) (.high 2), .directed .zero (.low 5), .empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0xaaaaaaeeeeeeeeaaaaaaaaa4a4a4a4 ++
      wordBlock 2 4 0xaa).toArray.map (fun i => commands[i]!)⟩

def b399_0 : List Nat := wordBlock 24 36 0x1be2db1c9e6f27715a2796de3097723107fe6e0a6d704f1c7064546d55dd70d4c275180377679774c20574e27774e7c585a7de83d02b82ee528410ad841b49a02d9ba98f32b5248599200b9921939b4ca49b4ef09879219879e597eee197f65f98f64398ec419b07229afafe
theorem h399_0 : d399.checked b399_0=true := by decide +kernel

def bad399 : List Nat := b399_0
theorem ok399 : d399.checked bad399=true :=
  h399_0

def codes575 : Array Nat := (wordBlock 8 32 0xe100e100e100e1000000000000000000e100e100e100e1000000000000000000).toArray
def d575 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.run,.run,.mark,.run],[2,49,49,14,49],(wordBlock 1 32 0xaa00aa00).toArray.map (fun i => commands[i]!)⟩

def b575_0 : List Nat := wordBlock 22 9 0x2c102ab0561ac18f8953f0a5554f955f330f643c3e3c71040b
theorem h575_0 : d575.checked b575_0=true := by decide +kernel

def bad575 : List Nat := b575_0
theorem ok575 : d575.checked bad575=true :=
  h575_0

def codes580 : Array Nat := (wordBlock 8 60 0xc1c1000000c10000000000c100c1000000c10d00000000000000000000000000c1c1000000c10000000000c100c1000000c10d0000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d580 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 5) .zero, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 2 60 0x280800880900000028080088090000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b580_0 : List Nat := wordBlock 22 25 0x64b3c2977c8c70c339c285f80287e0475ffe7c826f42119c2846eb22292c897a5a554f095585a691559ba582eb001c4c41725eaed4ac6b67e77e2397ec54b1b1e996cc5cd
theorem h580_0 : d580.checked b580_0=true := by decide +kernel

def bad580 : List Nat := b580_0
theorem ok580 : d580.checked bad580=true :=
  h580_0

def codes581 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e10000000000e100e10000000000e100e100e100e100e100e100e100e100e100e10000000000e100e10000000000 ++
      wordBlock 8 4 0xe100e100).toArray
def d581 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 1 60 0xaaaa0a0aaaaa0a0 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b581_0 : List Nat := wordBlock 24 48 0x751ed891d7e8934f1093982e92c41a92c666a09f0fa0c1e5b006fdb07042be622b7726b47746dc85b34a94eff4959ba3b1a7aebf256ac00682c09b6cbfe71ebfe9087b0043b3e957b4713db4723289c30289ddce992687a6c965b525edb5e181b60610b5a567b5a68dc43d74c47b7ba9bac6c638b1c671ecc673128f57769da8829db1b29db39c732f2f81ae749eacc6
theorem h581_0 : d581.checked b581_0=true := by decide +kernel

def bad581 : List Nat := b581_0
theorem ok581 : d581.checked bad581=true :=
  h581_0

end Seven.GateBits.Sparsealpha1betaRevPlan3
