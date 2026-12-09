module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs434FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2452

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69d156a26cf465, 0x68cfd6a1e8c228, 0x695116a30d3668, 0x68b0269a286018,
   0x68cdc519a8b230, 0x66d0d6d30cd436, 0x66d156d3311434, 0xcd218dc448cc6230,
   0x666d758a390449, 0x6691586b04d434, 0xd161afd699b48e36, 0xc09a6c351a38ca4f]

def area0 : Nat := 0x421806a0002afe0002adfe7b586e8b6a8c2ebdf09fcefc8ff000006ac8671ff0003cdffbef069d537f8fd3ffc9f7bdcbff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd2a22c9351882e07, 0xcd1b69f49a24c241, 0xd0a166a311845018, 0x66d15619a8b236,
   0x68aa6369845018, 0x69d1382b0cda18, 0x66cf56e30d1451, 0x68cfd7a1645c17,
   0x68cf4519e84817, 0x69d1582b3d3217, 0x6630875b312450, 0x620ea5da59040e]

def area1 : Nat := 0x3b91efc00900005b61ac41b00e781301a6069a12c56bd00000211adea0b000272915d40108ed45411c4672995e7eff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x657026a224bc10, 0xd3a5d0269b0d4650, 0x5fad4612ecc418, 0x5faa33d1645c24,
   0x66cdc59a48ba36, 0x60b00652006c24, 0x604c351a24a013, 0x66b13651a8c258,
   0x6690c7a36d1236, 0x6671369a64ca2e]

def area2 : Nat := 0x78400000015c62309000210c08010004822789082271e1c321840000000515000286b1006040800c401218800000020c3

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2452

namespace Seven.GateStar.Bank

theorem r034434514 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs514F.fits Hubs034N.sound Hubs434F.sound Hubs514F.sound true 0 Joint.F2452.selected Joint.F2452.complete

end Seven.GateStar.Bank
