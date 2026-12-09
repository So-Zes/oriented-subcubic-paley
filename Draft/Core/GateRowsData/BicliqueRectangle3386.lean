module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs444NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3386

def table : Masks.Tables := Masks.Tables.stored Hubs444N.chart Hubs033F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcda2aec6230cc452, 0x64d077c288922e, 0x67cfd76288be50, 0x65d13762dcba37,
   0x67ac750a249841, 0xd0e1ad46628ca228, 0x685045fa48b226, 0xcf5e89e43124823f,
   0x69ad265248a208, 0xd12209143164a83f, 0xc35d8a2311846010, 0x68900762fcca36]

def area0 : Nat := 0x44140000008df70201d6fcb78bfa33daefe6fff8ffe7db985822a21a2003ff70003b7fa26dd630fd2e95aff9e578b7ffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x64d05662890461, 0x69af4771a4a010, 0x61ac7512790459, 0x68d006db5d7692,
   0x64cf45f9a8b210, 0x5f8ea662dcce5d, 0x6550b7e3309a2f, 0x67cbf349144c17,
   0x69b256920c5c1b, 0xd39fad452a08d430, 0xb1d62a2449308a41, 0xd19e8d7612893231]

def area1 : Nat := 0x8aad654a0cea5b00010d616d1254eeb96de9ee95fedafe633802104225ac4b9802876c5ff59ce3bcf7ffd0253cd75bee3b

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x688f5662cd1441, 0x65d006e24d0441, 0x689077a218ba37, 0x67314882811a49,
   0x689256d19cba24, 0x66b1063af90459, 0xcfa2aec6228d0c31, 0xc51b49f4f2451241]

def area2 : Nat := 0x8138034000147b000326da3fe2d659f94ff823b0ff93fb04f806800000004b00000084000004010c001080200048008091

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨4,4,4⟩ ⟨0,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨4,4,4⟩ ⟨0,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3386

namespace Seven.GateStar.Bank

theorem r444033214 : AllLabels ⟨4,4,4⟩ ⟨0,3,3⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs444N.fits Hubs033F.fits Hubs214F.fits Hubs444N.sound Hubs033F.sound Hubs214F.sound false 1 Joint.F3386.selected Joint.F3386.complete

end Seven.GateStar.Bank
