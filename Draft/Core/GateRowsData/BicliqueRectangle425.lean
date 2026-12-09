module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs150FSound
public import Draft.Core.GateRowsData.Hubs540FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F425

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs150F.chart Hubs540F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a0354ec32, 0x1709ccaa54, 0x1a8a1c942d, 0x199cbdcca8,
   0x16b2301c0c, 0x1964aa3c3b, 0x17b3207a11, 0x1951dcd63b,
   0x1a7c8dca11, 0x1a9b952c95, 0x19b3850a11, 0x19548e02bc]

def area0 : Nat := 0xfd81766f91bf20dfaf420f1e0000000000001af46b8d0ab7e5e106e6471b3f3fa13fb3afdfeffdfefc69da037eb02000680000057015ebad48b40000001efc5bfc057eec1c246cc0020f9bf7eff9bbff6008a036a1dbbfdedd807d0000d00b5680007ad3fcd00d007ebdfffdfbe1822beeff1a30147fff7fefb805aefeffe7e7c8000000000001a77bb1affd02900756946880ebf7fbfc7dd0107493bc2434c000feac02eddfbf7fff7bf00

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x172abd2a46, 0x16ea344402, 0x1954756054, 0x1993c9cc11,
   0x1a43f4ee3a, 0x180bb94e74, 0x19d421ec7c, 0x18c1187e11,
   0x19eb00ec0c, 0x181bd9ce76, 0x18f339224c, 0x19fbc9d25c]

def area1 : Nat := 0x6fa3679efe7fff3e6826bf8fc8df3e40051bf42fedffeb7ef000000000000020700023f3a7da3c0f75fdd664f1a2402cde050c000c6000400181e80dfa9f908001bc8ff4c1e0018fce923f769801676bb9e76afbfebc069011b0f1d8fdf120001f92346be80fbfc000100230000b00031e03ffd08efd03e401f97019f680fef7680000c0381010018bbdbefdfc03872000007a76ed7e2fffcb80000100001f007f839b9f17efdf3700c1f97

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1953384408, 0x18b254a83b, 0x18b3c56495, 0x14d9d0b60c,
   0x1a03397050, 0x180add0611, 0x18ac01cc77, 0x1a8ba43e11,
   0x17b3c8a811, 0x19540cde54, 0x1359184407, 0x1a8ba41804]

def area2 : Nat := 0xfe02839fb23468000387801a340000000000098d7adf8c03a4e0000046011c4b4fbfe2ff6bffdfbeff8bffac00001ac06b0168d000002d7ff7eb7fb01eff8120e7ce8d118024ff8d780fe48030fc03f2001438320089b8000c0200000002912ac000d000e84160000bbe03fff00dc2cf019afe2011a34aff1b9fe0001181468c0009e0235f1000100911305d4a04000fe000370a00028018a00000ac4ab4603f825ad57ae0012f80bdfcc24

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a03293011, 0x19fc88de45, 0x180bb95095, 0x17d3d95a76,
   0x15a9e4e60c, 0x16b2c1500c, 0x16418c7a11, 0x19d4addc0c,
   0x154230fc22, 0x187adc7622, 0x172a54a84e, 0x1732547a2a]

def area3 : Nat := 0x181026daa3600fe4fcff71a007eec20000a983fedbdfc17a000c40dd6834dbff37fa7012b47bc58f5a8d60018311ad068dfff6efc603d00060006b51a406091b800001abfd2c79c06b01fbb08daa3e004836c5d0003b7cb000a3e38f9f000001f62b1700000040b387c000007da80340000000a1c68800002880b76400093675bfbc0000037da87c000003e24bed00002407700104000000c5d200005c21f0878000003edcf9f180001f18

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a8321063b, 0x19035d7883, 0x197bacee45]

def area4 : Nat := 0xfe005000002fa1340091000000090000000000328000000008a3404700028807400d1b000000000000000000000000000000a400012000000000000000279b14ed800ae000000000000000000000000232400904000c000000000000000006002142000001a00011000000000000000000000000000000000000000000000000000000080081080000000000000000000000000000000000000000000000000000000000000000000402142

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F425

namespace Seven.GateStar.Bank

theorem r001150540 : AllLabels ⟨0,0,1⟩ ⟨1,5,0⟩ ⟨5,4,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs150F.fits Hubs540F.fits Hubs001N.sound Hubs150F.sound Hubs540F.sound true 0 Joint.F425.selected Joint.F425.complete

end Seven.GateStar.Bank
