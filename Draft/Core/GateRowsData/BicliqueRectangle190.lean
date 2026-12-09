module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs051FSound
public import Draft.Core.GateRowsData.Hubs540FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F190

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs051F.chart Hubs540F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1953384403, 0x19021caa4a, 0x1359184407, 0x14aa0c2205,
   0x17b1141806, 0x1739383811, 0x199ca93a5a, 0x16b2301c0c,
   0x1a03c56a11, 0x178250f045, 0x180af10613, 0x197be53654]

def area0 : Nat := 0xdefffbbfeffdbfbeef7bffefffffff7fbefff3ffffff7ffff963bdcfe73ffeeffbfdcf7bbbff5ffffdfff7dffff5fd7fffdaeffbafee94b29aee29b8eebffcc774fbdd7f77fd57f4fbcfffbffefffbffefffbffefffbdbffebffaff6bffa7f6fffb7df776dbf63754dba0f79dfe5fdabefbffebbdaffefbdaffebfdffffffebfef7ffdfff3fede5a92da2feb3da6f6b2da7fe9d7b5b78b6afbfbfffdf79ffa798ffa6ef694a4bfdfff7eb6b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a7a552222, 0x1a448c8a0c, 0x183bd0b022, 0x18b3c56495,
   0x1632c0f00c, 0x19d421ec7c, 0x19d3e5cc77, 0x2e635914180a,
   0x16eae11a79, 0x1943c10658, 0x1953c07611, 0x15e2b0f804]

def area1 : Nat := 0x9e4eebbea2adbbca6c4101242f6b1683529b4aec6335a8920a0885a01482ca3b08c420b08ee736d21f4b7986f63bdacf682d21f5959047593905f59bf6afebf98a90bfbaee43b98e10abace883a20ec83b8ac4013a2f10df43ff9f701f10df43fd8ff47f7dfff7ffdffd7ffdfdf7eb69cb27b6d3dacf6befb7febfe4f6df7b5de55bc4ffdbdf7fffbdb6df797defffbff6fffbedb77dffffdffffdfffffffbdc8652139efb32c862fdbdbee

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1833a52c8d, 0x17b1d8b022, 0x180add0611, 0x17cb38f058,
   0x19fbc9d25c, 0x1902548a0d, 0x1963a56a4a, 0x1954817840,
   0x172a54f00c, 0x14aa0ca84e, 0x146930440c]

def area2 : Nat := 0xf7e5f7969a0f70eda7f71ada0000490584109000002101840a084820a084b602d82c216f9375ddb6375dda626189e63fd8fbc7ef9f9c4e70f5c76d9d9673cd547310dda62418986310d00000000000000000000000006188a2e10f124a929167269ed6e7299442550daaa710d2aa3f69fff7f6df7e4fe8fde7ff9dff75bdfcf6ffdddf7f7d3ef3ffdeff5b6cf7aefeb6de7ffbafabf79bda6eeabfadf79ffef1e5965012c9673f7d5ff4ffc

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F190

namespace Seven.GateStar.Bank

theorem r001051540 : AllLabels ⟨0,0,1⟩ ⟨0,5,1⟩ ⟨5,4,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs051F.fits Hubs540F.fits Hubs001N.sound Hubs051F.sound Hubs540F.sound true 2 Joint.F190.selected Joint.F190.complete

end Seven.GateStar.Bank
