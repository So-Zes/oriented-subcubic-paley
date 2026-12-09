module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs220FSound
public import Draft.Core.GateRowsData.Hubs304FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1993

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs304F.chart Hubs220F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31550190b013, 0x683085fa290e58, 0x2eb49a04980e, 0x33d98a88f226,
   0x6672e79218980e, 0x3396426cf01f, 0x34192349640d, 0x3368a3c0640d,
   0x33392ac4b013, 0x32c79218980e, 0x3338a411e0b9, 0x2fa75a75001b]

def area0 : Nat := 0x8829844000177e00013defdfa73ae939d747ffbb4eddfbf7e822c000000177e0000ff7f7fe5bb16d1864ab6c5b4f7fd77e

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3005bac4aa2f, 0x688fa601186226, 0x32675244980e, 0x331842fc501f,
   0x3086da18260d, 0x2c7489448e0b, 0x331843ad644c, 0x32b651e4aa0d,
   0x34d532386207, 0x341922fd644d, 0x2eb6a19c981e, 0x344921e0aa07]

def area1 : Nat := 0xa4000029825870a42be53f54290bf9c394afd4be43bc4a608004000225acff000212d1bec000b2deeff16f412d0b2a897

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2df4b1a8802f, 0x32c799e07e1c, 0x341782e49a0d, 0x3348a33cc840,
   0x32c5321cbe0e]

def area2 : Nat := 0x221880600004220000806000000000000000002ca70000000000000000018060001806000000060180000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1993

namespace Seven.GateStar.Bank

theorem r014304220 : AllLabels ⟨0,1,4⟩ ⟨3,0,4⟩ ⟨2,2,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs304F.fits Hubs220F.fits Hubs014N.sound Hubs304F.sound Hubs220F.sound false 2 Joint.F1993.selected Joint.F1993.complete

end Seven.GateStar.Bank
