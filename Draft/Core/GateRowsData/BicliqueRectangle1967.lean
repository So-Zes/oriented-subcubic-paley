module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs012FSound
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs133FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1967

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs133F.chart Hubs012F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x125548e839, 0x118d415a39, 0x118d40e839, 0x126d415a39,
   0x106811c272, 0x10b809c839, 0x10c008e839, 0xb90e639,
   0x103b9a3439, 0xc755672, 0x10bb1ce839, 0x10b89ea672]

def area0 : Nat := 0xb087649ffce002baa7fd3db5fffbff4e413baa76cdb29c000ffee008ff4f8e5aaa7fd3ff6ffdb8a23eedffeffd3ff6ffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x10e5255672, 0xb90e439, 0x106396a672, 0x109aa0e839,
   0x1071d95a39, 0x103aa1cc72, 0x10a0f55872, 0x1069d5c839,
   0x1070b1c839, 0x1150915872, 0x10a859cc72, 0x104475ccab]

def area1 : Nat := 0x169229267b8000eb7a39affa5ffe673bff9ffbbfffffb4000dfcbff267aa7aceb785b8fffd5f89eb18c67ff9df27fdbfff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc32a2e4, 0xd5a3439, 0x11e462a672, 0xb063439,
   0x118b855a72, 0xc75c800, 0xaac7200, 0x11d5415a39,
   0x10539a3439, 0xb915639, 0xc747200, 0x10c46c7200]

def area2 : Nat := 0xffffffdfff7feffffffce0003ffdffbd8c4ffffff5fffc000c63718b6313887ff97109ff9f18bff9ffe7e73718be737fef

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1074755039, 0x1080fa30ab, 0x980e800, 0x1088ea30ab,
   0x1188ea30ab, 0xa21c200, 0x1061c87600, 0x1080ea30ab,
   0x10b880e639, 0x1034695600, 0x10254c7400, 0x1012b5c200]

def area3 : Nat := 0xd4ff18ddcf4430800b7bd00033bd1cf2412d6ff59d9ceb5bf1040104145041000030048a60104da7229800031041040410

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x100c78e800, 0xd58e800, 0xc75c200]

def area4 : Nat := 0xb009650b00be52f9496100001650f949650b008000b00be520000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1967

namespace Seven.GateStar.Bank

theorem r014133012 : AllLabels ⟨0,1,4⟩ ⟨1,3,3⟩ ⟨0,1,2⟩ :=
  Masks.labels Hubs014N.fits Hubs133F.fits Hubs012F.fits Hubs014N.sound Hubs133F.sound Hubs012F.sound Joint.F1967.complete.read

end Seven.GateStar.Bank
