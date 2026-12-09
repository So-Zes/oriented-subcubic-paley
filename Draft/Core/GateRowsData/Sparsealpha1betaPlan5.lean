module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan5

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes850 : Array Nat := (wordBlock 8 60 0xc1000000c1000000000000000000000000000000000000000000000000000000c1000000 ++
      wordBlock 8 60 0xc1000000 ++
      wordBlock 8 8 0x0).toArray
def d850 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 1 60 0x880000008 ++
      wordBlock 1 60 0x8 ++
      wordBlock 1 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b850_0 : List Nat := wordBlock 24 12 0xe13d43e13cefd891d1d8918bd3fc82d36e5dc6ef8ac6ef60c42535c2845fbca904b9a57b
theorem h850_0 : d850.checked b850_0=true := by decide +kernel

def bad850 : List Nat := b850_0
theorem ok850 : d850.checked bad850=true :=
  h850_0

def codes851 : Array Nat := (wordBlock 8 60 0xe100e10000000000e100e100e100e1000000000000000000e100e10000000000e100e1000000000000000000e100e100e100e100e100e10000000000 ++
      wordBlock 8 60 0xf000f0043434343000000000000000043004300430043000000000000000000000000000000000043004300000000000000000000000000e100e100 ++
      wordBlock 8 8 0x0).toArray
def d851 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 1) (.low 1), .directed (.low 6) .zero]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark,.mark],[2,49,14,14,14,14,14],(wordBlock 2 60 0x440044440000440044000044444400 ++
      wordBlock 2 60 0xccaa00008888000000008800000044 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b851_0 : List Nat := wordBlock 26 60 0x8d5c256356bfd8d4e566321a5d8c6d48e31af2d8b4eed62ccedf8b19f3a2506d587347d61b109786c2ffe1938f585d5a7e149d15849d94e126acd848122611eafb83de05e0efe9583bf3fe0e6659831a0d6064a77813b01204e45c8129491ff26787fb2329fea5d87f2dc91f482447cd8d89f346807cbabd9f2db507bef29def58167bd5c69ecfc127b13591ea86487906211e1cf237854dd5dbe3a4763cb79d8f09275bc179d5aecd74ebb11cc378e62a55e98583b552639c53b056837e02b0c7805f ++
      wordBlock 26 40 0xa7e5c469f933da7bfd769c8899a6f9f5296ca7da5b1aa696a70da4f9ede93b911a4e9d9e8e959da3874fe8e0633a3727f68d9c9fa30d6028bdab5a2f62168aad07a1982f6853c10a13f8e67e2bdd9e9c126719f889513496544951948aeea5195b89464db25191209463b5250f96c943231650c8bf92fa1d24b5d1c8f8ddae3da575
theorem h851_0 : d851.checked b851_0=true := by decide +kernel

def b851_1 : List Nat := wordBlock 26 29 0x317a28dc496cbb125386c3e23a70f6cdec3db3670dc7fbc3272ef0c9bf7c32639f0c9823c0406070080e1b643bf6d8a3cdb3490febe7b11af9d9e6bd8fabaf3dad6bcb8e1af2e37abb392baecde8ebb3557aecc60eaf691daa1779ea7343d
theorem h851_1 : d851.checked b851_1=true := by decide +kernel

def bad851 : List Nat := (b851_0 ++ b851_1)
theorem ok851 : d851.checked bad851=true :=
  (PointBits.Chart.checked_append _ h851_0 h851_1)

def codes853 : Array Nat := (wordBlock 8 60 0xe1000000e100e100e100e100e100e147e100e147e165e100e165e100e100e100e100e100e1000000e100000000000000000000000000000000000000 ++
      wordBlock 8 60 0x6500650065006500000065000000650065006500650065000000000000000000650065006500650000000000000000006500000065000000e1000000 ++
      wordBlock 8 8 0x650000006500).toArray
def d853 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 2) (.low 2), .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 2 60 0x404444474764644444404000000000 ++
      wordBlock 2 60 0x888808088888000088880000808040 ++
      wordBlock 2 8 0x808).toArray.map (fun i => commands[i]!)⟩

def b853_0 : List Nat := wordBlock 26 60 0xa48c452919b04a4413d28d28dba22eb6e8516199621306521505938e30e4944e391c9fae3c8c968e343ea32f53a8ca16e227d7748354cda00e0ff7d552cdf42a0d7b6c91decce4973eefc5bf72576bb37d5aa12af692f8f5a09c2367732419a53bd658bd59962f53656aed595a7ac6569ea595a7a66569e8d958e8165639ed95135b65440f595103c65440e1951037651335d944cd264f9ff193e65d64f996193e65564f994d4275884511d9ceeaba02d873bcb2027f28b66a09aa4c819e0e005b3430 ++
      wordBlock 26 40 0xbb6e7eee94574b945a3ede4e1db77584eddb80db7487f6dc8bedb6fd776db5fcdb6b26f6d6a762b2efadac86e4ab1e88d2c387a9b0e1c06b9ee44ae6a65ab5f1adacd476ab324e8acc9396b31bb8aba9d7aad375fab41556ac6f45aaf64d6ab4325aaab456aa1705aa603d6a264f3a64e23e948954a4fcd12935d34a4b1c9292b7c6
theorem h853_0 : d853.checked b853_0=true := by decide +kernel

def b853_1 : List Nat := wordBlock 26 23 0x31f9047c6161c7181f17c5d7407148f53c40667b0f2727c3c9a6f0b29f3c2c43070b10bbc2c2467065c6fc136c86fb9f53be83a0ef5f052bd7be72ef63e9bbbda46edfaebbb70fbeedc3ea
theorem h853_1 : d853.checked b853_1=true := by decide +kernel

def bad853 : List Nat := (b853_0 ++ b853_1)
theorem ok853 : d853.checked bad853=true :=
  (PointBits.Chart.checked_append _ h853_0 h853_1)

def codes857 : Array Nat := (wordBlock 8 60 0x25002500000000000000000000000000000000004300430043004300e100e100e100e100e187e187e187e187e100e100e100e100e187e187e187e187 ++
      wordBlock 8 4 0x25002500).toArray
def d857 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .directed .zero (.low 5), .empty, .directed (.high 1) (.low 1), .directed (.low 1) (.high 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 3 60 0x8a249249249249269a69a28a28a20820828a28a208208 ++
      wordBlock 3 4 0x8a2).toArray.map (fun i => commands[i]!)⟩

def b857_0 : List Nat := wordBlock 24 60 0xbdb4feb8670db80339b7d0fdb7d009b56a65b24f09af9e8da9c2e9a9c2bfa8e1eda511c1a4c77da2ba45a28398a18d0da0ad0d997ba59754e39636be9628c396261e941ab49312a98f7fe98f7fa38e08cf8d2a038bfb978b67a989ee5f84b4a783c6b7810df280796a7c5efa7bf1fb7a51c27a06e47a069078448a77f7b45c7302545e4c3d8fda3d77ae358d492610011ec7ed16923e140f020df2120b2e91097ab607ffd604c06b0285ee0144da00a26d0076be ++
      wordBlock 24 6 0xc80f0ac7dfffc7c402c7c3b9c3ada9bf3f9c
theorem h857_0 : d857.checked b857_0=true := by decide +kernel

def bad857 : List Nat := b857_0
theorem ok857 : d857.checked bad857=true :=
  h857_0

def codes859 : Array Nat := (wordBlock 8 60 0xe100000000000000e1000000e10000000000e100e10000000000e100e100000000000000e10000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0x69000000000000006900000087000000000000008700000000000000870000000000000087000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d859 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 3) (.low 3), .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 2 60 0x400040400440044000400000000000 ++
      wordBlock 2 60 0xc000c080008000800080000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b859_0 : List Nat := wordBlock 26 48 0xc39a496f88ec5b94e60ae52ecab94904ae5195ab943a8ae503eab93e4cae33a8db884206ddf1b1b52c062bc2544ab6e576a88b9faa2039ea8762faa1addea860bfaa1581ea84b4fa9be806a4ea99a8131de93da0ea3dcf128930c3a24982e891b53a24426e8905e3a23ecae88f073a1cec7a8516ed919dd2a2fb2a38703d9214a9ad7cdf1a5df4c0976a54f1bfe69b6f6c22d9c39b165d480595e4f6
theorem h859_0 : d859.checked b859_0=true := by decide +kernel

def bad859 : List Nat := b859_0
theorem ok859 : d859.checked bad859=true :=
  h859_0

def codes861 : Array Nat := (wordBlock 8 60 0xe100e100e100e10000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d861 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 1 60 0xaa0000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b861_0 : List Nat := wordBlock 24 3 0xc8490eb712c59668c5
theorem h861_0 : d861.checked b861_0=true := by decide +kernel

def bad861 : List Nat := b861_0
theorem ok861 : d861.checked bad861=true :=
  h861_0

def codes871 : Array Nat := (wordBlock 8 60 0xe1000000e1000000e1000000e1000000 ++
      wordBlock 8 4 0x0).toArray
def d871 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x8888 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b871_0 : List Nat := wordBlock 24 3 0xc7e8b1be8d0bb3040a
theorem h871_0 : d871.checked b871_0=true := by decide +kernel

def bad871 : List Nat := b871_0
theorem ok871 : d871.checked bad871=true :=
  h871_0

def codes875 : Array Nat := (wordBlock 8 60 0xe100e10000000000e100e10000000000e100e10000000000e100e10000000000 ++
      wordBlock 8 4 0x0).toArray
def d875 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 1 60 0xa0a0a0a0 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b875_0 : List Nat := wordBlock 24 6 0xa3dc7fa34b6c854bdf84f05f7c9b927c8063
theorem h875_0 : d875.checked b875_0=true := by decide +kernel

def bad875 : List Nat := b875_0
theorem ok875 : d875.checked bad875=true :=
  h875_0

def codes877 : Array Nat := (wordBlock 8 60 0xe10fe10000000000e100e10000000000e10fe10000000000e100e100000000000000e1000000e1000000e100000000000000e1000000e1000000 ++
      wordBlock 8 60 0x8b0000008b00000000000000000000008b0000008b000000a9000000000000000000000000000000a900000000000000000000000000e1000000 ++
      wordBlock 8 8 0x0).toArray
def d877 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero, .directed (.high 4) (.low 4), .directed (.low 4) (.high 4)]
  ⟨[.tip,.mark,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0xa20000820000a200008200000200200200000200200 ++
      wordBlock 3 60 0x20020000000020020018000000000018000000000200 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b877_0 : List Nat := wordBlock 26 60 0xa8dd9ce948660a50ecf29415aaa4d92ca8f365aa3c144e89c23ba2705de89c0b3a26ffbe89bf2ba26f99e89bda3a1c5baa49ac158a303e21513557d49ad5db4ab06f9a43da8b8af692bec1a298a3681b03da066b3681855da0569f67a20359e880867a20159e88036790fed9e3943678a4bd9e23d3671a5899c695f671a5719c6959667643999c8fa6670e7999be426615a2d98568a6615a199856852c7895cb1d2432c7339cb1c78b26622f0998360265f81099734c1661dc0597cb8165b290596748 ++
      wordBlock 26 30 0xc51907ef6030fb97d45ae5f452b97ce3ae5f2cab97c81ae5f142b97c1fae45ef7b904f4ee3ee41b8e0cb6e16c01b85a282dd5c49ae17df2af3cefabc5d76ae8115ab6d5eea8c8dfaa3206ea8c757aa31a4ea8c5cfaa3142ea8c447a97f4eea57e4f
theorem h877_0 : d877.checked b877_0=true := by decide +kernel

def bad877 : List Nat := b877_0
theorem ok877 : d877.checked bad877=true :=
  h877_0

end Seven.GateBits.Sparsealpha1betaPlan5
