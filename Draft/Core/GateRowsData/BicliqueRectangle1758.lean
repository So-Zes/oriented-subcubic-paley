module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs435FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1758

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs143F.chart Hubs435F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x109862a438, 0x10a2215438, 0x10528e3638, 0x105b8cea38,
   0x1069d6a438, 0x109b04ea38, 0x1353b1543c, 0x10f2edc63e,
   0x107b8cea3c, 0x105a295438, 0x107b72a871, 0x105a29543c]

def area0 : Nat := 0x339d29ee2fdadea3aa8d7a33a092bbfc8c6e3b98c60000afcf3dff2ff2ffedee3bbadffbbfebefbdfadee3bbee76318000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x106b8aaa38, 0xd4a3638, 0x138b81543c, 0x134a8e3638,
   0x1053c23670, 0x109c01c675, 0x106d10ea3e, 0x10f2ddc43e,
   0xc715c70, 0x118c015405, 0x10986e3870, 0x10a5195c70]

def area1 : Nat := 0xffdf99ebfff9d6fffffffb7fbdff9bf7fbcffffccf96ebd7ff7dfdbebffffdff7fffffb7fbdff9ffddb7fffcce696fbd7f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x118944e203, 0x10b862a438, 0x10226ea803, 0x118b8aa803,
   0x134a29543c, 0x107b0dc675, 0xd55c0a9, 0x109b4aa8a9,
   0x102181c403, 0x10986e363c, 0x10c2edc63e, 0x11638cea3c]

def area2 : Nat := 0x6bf76ffddfd6d76ffded1dfff7755ff765be5b7fff6b7d251abffbffebbfafeeffeadfefff166bffeada69b3bff4b7fa7b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x100c555405, 0x134ba9543c]

def area3 : Nat := 0x808e008c026022800a001c0260080002002000310dc02c000208229aa08c298800a0018002002aaec00000000000000ab8

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1758

namespace Seven.GateStar.Bank

theorem r013143435 : AllLabels ⟨0,1,3⟩ ⟨1,4,3⟩ ⟨4,3,5⟩ :=
  Masks.labels Hubs013N.fits Hubs143F.fits Hubs435F.fits Hubs013N.sound Hubs143F.sound Hubs435F.sound Joint.F1758.complete.read

end Seven.GateStar.Bank
