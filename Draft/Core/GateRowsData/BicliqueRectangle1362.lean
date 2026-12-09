module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs305FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1362

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs305F.chart Hubs123F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x15f9284410, 0xcbe0eb0, 0x17d3b48a21, 0x185ba42208,
   0x15e230fa0c, 0x184bc57877, 0xca90654, 0x14b9fc940c,
   0x1839f0b420, 0x1953a51e0a, 0x1902c88c11, 0x17b230a80a]

def area0 : Nat := 0xdff7dde1fb77effbabfddfefff8001ffebeabffeffff7ffbffdf407bf9ffefff9ffdfe7fdfffdfffeffffffda00fff5ff5fff3f80bcfdbffd9fc05e008fe7df7fffedbfff27fff7df00d7f7dffbffe7effbeef0ffffedeffefef7fffff7eaff743ffb7bf9bdadcffffffdfefffffedff01f406cffff7ff7bff9ffffbfffffe7ffdbce01e8001fffeffef7ff3fff962401fc000b7fefffbdf3ffedfdffffee5c06ffffefff2ffffeaff777ff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a6a34400c, 0x19dbc56454, 0x1a03b9685a, 0x17cb351a43,
   0x173a54ee14, 0x184ae0f222, 0x19cbe59c4b, 0x16da30ac0c,
   0x15e2ccbe0c, 0x1a6bc52a12, 0x14b20c960a, 0x1843b96c7c]

def area1 : Nat := 0x40ffb7bf1ff8f60157df9dfd77ff01efdfffe80d00f7e28f1d7ffb7901ff5efce034a3ddbfb3fefefdffffff3d5f7e77ffd7fc0690147d807fd9c00fe035ffede407fd7d8055f7ef7ffccffb3847ffff63557df9ffd7fff7ffffffbe00036fabd780fed81fbff42bd6de7ff91f622b006dfdfff0000036ffff7d6fed8fffeffc0200003df801440000000000017db37fffff807dbdffffffef5f6cdfffffe03fff3ffffffbc8379bf7fb9df

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1943ac8c0c, 0xaf11a0c, 0x18fba4f40a, 0x197c1d74b5]

def area2 : Nat := 0x2c0001fc03e00000000000000000000000000580003f807c02c0001fc03e0160000fe01f000000000000000000000000000000000000000000000000000b00007f00f800000000000000023feefe29fe0007f77f0057008ffbbf8a7ff5ee61d80fbec000000000001d7aff77f3ad70000000000000000000000003af730ec07df7d7a980003a800003fbbf802b8001fddfc015c02300ec029f6011ff77f14ff

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,5⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,5⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1362

namespace Seven.GateStar.Bank

theorem r011305123 : AllLabels ⟨0,1,1⟩ ⟨3,0,5⟩ ⟨1,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs305F.fits Hubs123F.fits Hubs011N.sound Hubs305F.sound Hubs123F.sound false 2 Joint.F1362.selected Joint.F1362.complete

end Seven.GateStar.Bank
