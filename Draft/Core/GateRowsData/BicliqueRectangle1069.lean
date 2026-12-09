module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1069

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs110F.chart Hubs140F.chart
abbrev Covered := Masks.Cover ⟨7,196,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xa590e4e, 0x8250e4e, 0x9e9ac5c, 0x849ba6b,
   0xa7c4a4e, 0x8261e64, 0x8914832, 0x84a1e5c,
   0x8110e4e, 0x805ba6b, 0x8769e32, 0x859ee4e]

def area0 : Nat := 0xdef3ffaedb5df6fbe3bfeffdffffefbbff2ffd39caffd40004e633dbb6ef9e2fce7dfb778ffbbf7ed9c27cc79ca0002392af61c746799df68e63f6cffd9df4ffb99c6af6374cffd00006d33beebf3bfe6bd2ffceff3efeaff3bfefff3ffce0000286cb7bbd7ffecca4a968fa4ddb7ffb1613feeeb7bfb30000000defbbfbffefdf2fdeffff7fdfffbf7efff2ffdfffb1ed2392cf73ff7ffffff7ffeffffffffffffffffefffffc87ffd6396

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x809ac5c, 0x9b1685c, 0x895ba6b, 0x83dd664,
   0x825da64, 0x9ca1e5c, 0xaac044e, 0xa928687,
   0x9ca9e32, 0x8211c32, 0x9e54a5c, 0x9e4a4a4]

def area1 : Nat := 0xddf7ed9ef754d0df777ddff57fddcf751d4dd74000ff554e18e693936a4bd6b7fecf78fee9fb3bfe95213febfba0a49391ff7ffddffffdfffffffddff5fffdffffdffff7c000ff57fdffffffdebf6fff7dfbbffeffb894afffffeeff7bfe69f77fdbcedfbdf7fcffaffefffb7ff9ffffbedbfaffecffe6000339ffffffdfffefdfffffffffffffffffffbdeffffffba9e7bfffdffffdf7fbfffffffffffffffffffffffefddf7ffeff77fcf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xa94044e, 0xb911e32, 0x821ac5c, 0xa394832,
   0x84a1e64, 0xaac4a4e, 0x8958032, 0x895c8a4,
   0x904326b, 0x8410e4e, 0x9ec56d6, 0x8269e32]

def area2 : Nat := 0xffefffbffe5ef3fbefffbffefffbffefff3bacdec37fe629adf3ffffffffffffffff7bffef7ffffed514feefffbfd2ffaeff7bffe9cb9db69efaf36775a7befed9dd4fff8fde0003faefffdfcf7d2f7ffffbf7ffffbdfcbdffffefff7dfff7d24000cfebff27f6ffebbdeffebffe7ffbdfafffbff6cb681ec0000ff7ffffffefffffffff7ffffffffffffbf6fffffff7fe7faeffbdef7fd8f7fbfde7f69ffffff3ffaf7fdfcc5feffd2c000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x8498087, 0x80a6087, 0x87590c0, 0xae5bc5c,
   0xb758032, 0x9e54832, 0xa950e4e, 0x9ae1e32,
   0x8edc864, 0xa7dee4e, 0xa94c84e, 0xb00086b]

def area3 : Nat := 0xfff3ffc3ff1ffcbff3ffc5ff2ffc7b71df0fff00000003ffcfdf3fde7b7bffe3ff3efefff9ffefff95f0ffb2a8a64bb7fcfcfffbffffffbffefffbffefffbffefffbc9673ebbfdfbfb7dffbffcbf7bfff3ff7fdc5ff0ffdff79ff9ffb00000003ffefffffffff7ffffffffffffffffffffffffffff3e9bfdffbffddf37dc7b71ffc3ff3fdc5ff0ffcff715f4fff0000dd737fc9d71b6cef3bfffbff6bcc5f72f69bf7bffd967308cdd71bee

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x8761e64, 0x90a1e64, 0x8254832, 0x8229064,
   0xaae6032, 0x84a9064, 0x8261e32]

def area4 : Nat := 0xfffbfeeefbbff6fffbffefff9beef7d3ffefff8ffc9eb8000fffbf6efffbdf4fffbffcfff8208ffd3ffeefbbffc9ebbff4ffd31049ed1df416d310416d0000ffd05b400031040003ff4fffaf6aefbbdf4fffaff8fff8208f7d3ffeefb8ff89eb80009eebffeeb1be72ababade9ef9be62103ffaffe80009eb9650fff3f7c9ff3ff6bff3ff67fd0b68ffd3ff6ffd3ffc0003ff40000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1069

namespace Seven.GateStar.Bank

theorem r005110140 : AllLabels ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨1,4,0⟩ :=
  Masks.labels Hubs005N.fits Hubs110F.fits Hubs140F.fits Hubs005N.sound Hubs110F.sound Hubs140F.sound Joint.F1069.complete.read

end Seven.GateStar.Bank
