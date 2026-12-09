module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs153FSound
public import Draft.Core.GateRowsData.Hubs240FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F428

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs153F.chart Hubs240F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19d41dce83, 0x1a4419d283, 0x195459949d, 0x197b391845,
   0x1953d9e222, 0x199338f822, 0x197be4a839, 0x17b190b40c,
   0x1943b96022, 0x1992911a45, 0x17caacee45, 0x17fb9d2877]

def area0 : Nat := 0xffdfb7ffdfebbf37fffbf766bfdfff7ef51bf7ffffff7ff5f7efcfef47faffffffbffeff7eff5e6a57ff01fcc7f01fcb8001fffffbdb8fdeb5d82487c03f9ffffda7fbff9376fcf9700bf7b95fbdfe9fffffffffff7ffedf1e767ffeacdd0f7ebc7bfa7c6fffd67fefdffffee1dff7afbffffae7fbdf76ffffff7dfff7fffff3fcd0174edc00030ed7ae7a007b3f6ffff7807fde9eb7fdffffc8fe01dff7c03fff01effffff7f7f8db1b57f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a5bc4f811, 0x1a33d9180a, 0x19fbd9a811, 0x33672338f021,
   0x174a751a5a, 0x1723390646, 0x1944051411, 0x18b3c51a4a,
   0x1a04410e32, 0x1a4250c20c, 0x197c58f214, 0x19d3d93a36]

def area1 : Nat := 0xe9b1a3efc03a7f7fdbcff01e7fffeaf7f806fabfe68fb80644f9d677fe03ff7f7cb96b00dfee77bfff80fbfd18001fc0376f8c046ee01bedcfb3fff01b1bef48f3f80ef03972c788000fa8feb96603ff1eed1ae40093e7dfad66bddbdfff313fdfff3eeff9d7bfdbdafffdedd77fcdf57e357be3f4fdfb01fc99728c5e80c3f7400ca7c6f74cdc000fee4e237f0b0420804000f7ffe80fefcff4ffcc0007800fbbfe0007fffcfbf77b747fd

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19d4592a65, 0x15aa0cb411, 0x173a54f045, 0x197b58de15,
   0x1833c48a0c, 0x180b396a4a, 0x1952e0d40c, 0x19d384f00a]

def area2 : Nat := 0xfe80131004f11b74a9c00748cd981e00017072cc8f0e00fd2ebb422e00f90db363c080228a4e8d62000147400040000b00b66578000fc10040017005c032ed000000042000000000000ffa352800831db4629f803603fe9ddde6d0fbff7fcfbbfd7f7934edd8946fef93bb7e8d5afbad7bf91eefefd5aeea8e8ffdfb7ffff3fffebda36ce79dfd7800dd4051e7fd034fe07fff00a5d390000debdbfdcff01fff80cdba4a001ef1807fb0d7d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,5,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,5,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F428

namespace Seven.GateStar.Bank

theorem r001153240 : AllLabels ⟨0,0,1⟩ ⟨1,5,3⟩ ⟨2,4,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs153F.fits Hubs240F.fits Hubs001N.sound Hubs153F.sound Hubs240F.sound true 0 Joint.F428.selected Joint.F428.complete

end Seven.GateStar.Bank
