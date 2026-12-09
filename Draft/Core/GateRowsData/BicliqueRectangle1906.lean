module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs435FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1906

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs435F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3528e38cea1b, 0x3558cc55c03e, 0x31b5526cea38, 0x3549b38d5c70,
   0x3548daa4ea3e, 0x3528dba0e01a, 0x688f0548e06016, 0x31c702a43013,
   0x3528e1c0500d, 0x354a738ce21b, 0x2e2388f06203, 0x3558cb5ce006]

def area0 : Nat := 0xffb7980b80005fffc8e705fff780ddfee2fafafffffff77ff97ebd7bf60007ffbffffdfedede7fef7fffffffffffffaefadfffffffeff75ffffdeddaffbfffffffffeffffbff7bfd7ffffffffffffefffffffffdfffff80e602e000003ff239c17ffde0377fb8beb8901f7ffddffe5faf5efd8001ffeb873f7fb7b79ffbdfffffefffd9dfebbea7fcddfffbfdd6ff7f7b76bfeffffffbfffbfffcefdeff5ffedeff7fffffbfffffbfff7fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x30570218be38, 0x354712b8e218, 0x354a738d5c70, 0x32d8cb896675,
   0x3558e36c701f, 0x3528cb807c18, 0x35289b8d5c70, 0x33e8239c781f,
   0x31b6d9d4d438, 0x3198ab8c7c2f, 0x352a7470e037, 0x2e36a2b8e05f]

def area1 : Nat := 0x16d89806bd3a00fe000125fec00001fc06f017e4fe63fdd779724800b0a8c807c00006df7fffffda817f016afb28d7bff829fb73b4ef93ffb7f98df75fc5be5eaee75fad37e4855f7dfb6fbb6e43ff3cbdad98b7fffc0000001a80e803f8000497fb0000000000006fffd967f35dffed2003c2a3303ff2861bfdffdf407f05fc07fffcbcfeffe37ffe5bd39c4ffff9251fdf7fc9ff96fb9d7eaafe837575f7ffff49d90ffcf2feb400ddfff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31b5f9e0e00d, 0x331712ed1813, 0x6a500381605828]

def area2 : Nat := 0x1b806e0148000fe01700000000000000000000000000000000000000000000ca03100000006e00b800000000000000000000000000000008802200000006e01b804b0003f80c800075e6000000074000d202000000006e01b80520003f805c000000000000012dabf8e020000000000000004f0003680c400060f1b802e0000000000000096d17cf010001d2a36280880000001b806e012ea81fe03200

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,3,5⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,3,5⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1906

namespace Seven.GateStar.Bank

theorem r013435414 : AllLabels ⟨0,1,3⟩ ⟨4,3,5⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs435F.fits Hubs414F.fits Hubs013N.sound Hubs435F.sound Hubs414F.sound true 0 Joint.F1906.selected Joint.F1906.complete

end Seven.GateStar.Bank
