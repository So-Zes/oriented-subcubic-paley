module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs153FSound
public import Draft.Core.GateRowsData.Hubs231FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F427

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs153F.chart Hubs231F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb390645, 0x19439d3263, 0xbd9d222, 0x1a94aa0c8d,
   0x195be4f446, 0x1943b8e211, 0x19fba9beb8, 0x178a34b40c,
   0x1952309c21, 0x19fc19d2b5, 0x195338f801, 0x19d39d3a11]

def area0 : Nat := 0xfffe7ffefffefffef96bf7faef9f3efcd1aaf7ffdfff7bf7ffedd7bfced0ffffffbfffffdeff758fd1f5ff462802a0005fbffcfffbcfbbd06e111e7e803fffdffffff7e2002a00000008fa37ff8dbaaffe3bf7e76ba7fefefff6fff7effd3f3ef77b7efdfbb3c7bbfbfffbfdd7df67853f7ff8e3f3cfbfbffefffffdffbfffffff98b77fdc717ebe7dccf78cfe0028400000009fffffffe3dfa90147eddffa3fffeffffdf6f6fff7f237fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17c321288c, 0x17b2d55c7c, 0x17b39d0606, 0x1993a97092,
   0x1941dce821, 0x1749f0b411, 0x180a55186b, 0x1833211a13,
   0x1993d9ba95, 0x1a441cd246, 0x1713390614, 0x17cbb9c20a]

def area1 : Nat := 0xefbd86ebddfff976d9dbf55e7bfffafcd7ee7aff2eff7d76dffff37ffed037efe13bbe68dfebf82ffdbef96fff6fefdf7be39c0310193bbd59b81486803fff01fff346e01d8072ec000ffff8bff7fffa07cf9d1e14ddf6cd396afed3eecb159ed5e8bef7facb9fcfff58ad2ff57afff5fe13ffe8bdf876495fb933f67fc5ffff46ffbdd46bff5e180fe1067377ae88001fdf0009c76b101f629300000000000fedd796eb3d1fd6294bfd168

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1aaa646414, 0x19439d3259, 0x1943f59c54, 0x19f990980c,
   0x1419c48a0a, 0x18e3d9d2b5, 0x1671147821, 0x16a20cb411,
   0x1a33b92883, 0x18b275180c]

def area2 : Nat := 0xfb9fbfffd77cfecfd9fff5dfdf83bffff513f3f3dfbffe7eb7b9ceff6e42fff475fff734fe6e7bfbf380fc422801a8005fbfbe7ffed6ff98cf1b7eb01fdfe73cb0000ffff1f67e58d7f019807efc580348fdfbdfba01c8023fa07ed3e2450db676692e000510946beb1003f80ddae9c1a31aa568b2e042bf4afd36a018f903f36e70003fc1ff5c58001c4051e7ce0730158000f7068c089526a00003e81580000000440100188000ff05f00

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,5,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,5,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F427

namespace Seven.GateStar.Bank

theorem r001153231 : AllLabels ⟨0,0,1⟩ ⟨1,5,3⟩ ⟨2,3,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs153F.fits Hubs231F.fits Hubs001N.sound Hubs153F.sound Hubs231F.sound true 0 Joint.F427.selected Joint.F427.complete

end Seven.GateStar.Bank
