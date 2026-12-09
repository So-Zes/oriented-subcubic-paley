module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs132FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F308

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs132F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1721e8de61, 0x18ebd01006, 0x17ea8d2464, 0x1a32286c30,
   0x1612ecc217, 0x1a33b190a3, 0x19b4b1e89b, 0x1519e8ca28,
   0x151984aa08, 0x1a33d19418, 0x1a644e0a51, 0x1a3228f210]

def area0 : Nat := 0xff6ffcffea2d98be3cd58353e7cfdf3f7ab1bfddebffffdb8b66d59affee58d03bd4fffee258d3ea2cabfe24eaf34fd78dff8f7ebffedc5b374dddbf7ee7cbde3f7ab96607cfd2455bfbf7ffcffecffcb77aedb952a3fdbff3bfcbb78ffef35eadff9f3f7cfdead7ff772bffff6eed9b466bffb971e1ef73fffbb97bffbbb6eff893abcdbf5e37febdfefffb776edd3776fdfb9f2f78fdfae5ebdfbfdf3f6fefcfff3ffa3ff0fdc3b46e1a8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1621647830, 0xbb12449, 0xc55e862, 0x19d49a2a61,
   0xbb14651, 0xc95b88a, 0x1559046c28, 0x1559641003,
   0x1618d85c20, 0xcb9a830, 0x1a743e0a51, 0x19b24d1472]

def area1 : Nat := 0xbe3eb0168ba38b9f2c983162c008f6340ef1e1e186ef1abd7096ef85ff44d1fdcbefafff5e0cfa55c35fee187ef1edd78e2a1add73f7ebc6bd6e8f9a36c79f5e31faf097f780aebadd3802290000ba30b9e38f8e941fdf9bfedec37f2efd9372ed97b644f8d927c4b973e7fc2fd7e18302aedc147464d9ff07fde777efcf537ffdb3f5cd9b265fff8f7fecffbe2e40b9d267d7836c9bb235d079e3e67c89f7ddb73ee5c1a7f2e4cbb62a49f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xa8d0428, 0xc15e808, 0x176248ea39, 0x1518e44017]

def area2 : Nat := 0xd601189960e5c3020058000025e8de0068dd202100d70b468970c6821e3c001013744ddba400003a20e9d32e48d043468119a36e89fbf5cb87075cbd7a40811a0068d0000000d0034689600180960e5810000480000148040244080004488120040801a36801a374080003408d1a04011a2068d002404dd0376e8102046881a3c0092b400d1a24668dba06edd120000d12346812046881a340181223400d1e0408500140030040001200000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F308

namespace Seven.GateStar.Bank

theorem r001132243 : AllLabels ⟨0,0,1⟩ ⟨1,3,2⟩ ⟨2,4,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs132F.fits Hubs243F.fits Hubs001N.sound Hubs132F.sound Hubs243F.sound true 2 Joint.F308.selected Joint.F308.complete

end Seven.GateStar.Bank
