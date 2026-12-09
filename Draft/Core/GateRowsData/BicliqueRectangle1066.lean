module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1066

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs044F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0x1a32ace403, 0x18ea8c7205, 0x1ab3f5902e, 0x19c1a8c618,
   0x14e1446a28, 0x1a31a85a01, 0x1519443403, 0x17eb183003]

def area0 : Nat := 0xffffbffffbcff7ffffffdfffbfff3ffbfffffffdfffbfffffefffbfffffefffffefffdfffbbfefffffffefffdfffbfffff9f79bd76fba7ffffffffdfffbfffffff7ffbffbdfffbfd7f7efffbdfffbcfb7ffefffdfffbbfe3ffbfffefffdfffbfff3faf7d9ffffbeffeafebffdfffbbfefffe7feafffdfffbffbffabff9fefffcdb6afe8ffdfffbbfefffe7feafefdf7fbfe9ef9bfb8e6eff85f6bff8ffcfffbffffffe7febfebdf7fbfc067

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1973890c18, 0xd59c818, 0x14d990601a, 0x186afca204,
   0x1a718ca203, 0x19b31c5027, 0x1893187228, 0x1ab3906a05,
   0xd39a818, 0xb0cd428, 0x186b507201, 0x1893507830]

def area1 : Nat := 0x8005651065a7ff49e63ff02093758ffe3768ef43b5020b6f7f0bd6510002e43eb7c120820bad78486adaca7a8c4822fe53a28f7dfbffcfd7fbee1ff3bf2fffaffffdfaefcdf4fbbffdfb0ad6fd33ffe53cb7c12043296f7f7dd6d9db7d8cce3bfe73a28f5bfb3fd010c37c084432a4fef3df4db537d1dce3bfdffe6fd241a73e2faebfebffa7ebbff8ff6bfaeff2b6da62bbf7f0bd6510003e53eb7c120c32bad7c6d7edbdb7f8c4c33fe53

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd19faa3, 0x1a7390d404, 0x16a19c6006, 0x16a1a84001,
   0x1a32887828, 0x1893508e30, 0xaace428, 0xc747230,
   0xc34a230, 0xcda2a9b, 0x1ab3914601, 0x1391445202]

def area2 : Nat := 0xc63d0d4318def708235bddbfded53fdd6fece3f7fefbfbded863d0d4318def7082212ddbfded53fdd6fe8e3f7debafbde9d72e08221034bd00035bd02428c21692098c43412cc30f5df863ddf737bdfff08239ffdbfdfdf3ffd7ffefffffebffbdf9d34ffbf37bfffd5ffdbff4fbaffb3fff7fb6bfdfe6efbfffb426001000016d51a615b50000450029269b42645a4430955dd6f74db318fce708239ffd3fdcdab6ff0deef7fdfe73fbda9

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a718ca202, 0x16a30cd404, 0x1a31903005, 0x1a728ca219,
   0x16a1445001, 0x1a318c3002, 0x13517c5002, 0x18ab0cf204,
   0x19b4543005, 0x1639445005, 0x1a73193605, 0x186afca208]

def area3 : Nat := 0x9ffc12500023cf04a27fd936c5fcdffc5fa9ff27fd9eef7ff86f812503080c604821bd0000120c7bc12096f652d87ab56f992f4e7030b7ff86283f4c3ff1eb1f9e59b9bed7f5cb6f7ff86f8125000000004821bd0000120c7bc12086f212d86a9165b2dc000802684321205f5936cdfc97d4cda2370dfc924eda7924d4ef00014d7432c5f5936d5ff17d14d317f05b5924f5f797fc048030a4ff00001bc00020ca97bc1f896f452c858e46b

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x16a30c500c, 0x18a8c85218, 0x1371446a18]

def area4 : Nat := 0xb463690000000808c000000236b0fd602200042410b4236d439800000000004bfc08600012db0088268431800000892480000000252c401000000035a094b04a000025a0d68252cc430000000252c401000000035a094b04a000025a0d68252cc430000000000000000000000000000000000000000000000000439800000000004bfc08600012db0088268431800000892480b463690000000808c000000236b0fd602200042410b4236d

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1066

namespace Seven.GateStar.Bank

theorem r005044210 : AllLabels ⟨0,0,5⟩ ⟨0,4,4⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs005N.fits Hubs044F.fits Hubs210F.fits Hubs005N.sound Hubs044F.sound Hubs210F.sound Joint.F1066.complete.read

end Seven.GateStar.Bank
