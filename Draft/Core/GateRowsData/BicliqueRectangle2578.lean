module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs313FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2578

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs313F.chart Hubs543F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x14b9f48824, 0x19b308f608, 0x1a3331100b, 0x166298ca2f,
   0x176248900c, 0x18a9242008, 0x19f3202009, 0x15da48a217,
   0x1a2b288226, 0x15d1f46408, 0x17a274820b, 0x192a18920d]

def area0 : Nat := 0x2b73eddf4daed4f5fffffbfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x174248920d, 0x1928c8400f, 0x179ae4820b, 0x19743d6617,
   0x1973dd761b, 0x19f4846420, 0x192ae86c08, 0x15da401e09,
   0x19e4156609, 0x18615c400f, 0x179a6c6e10, 0x1a72088216]

def area1 : Nat := 0x1e893ab0ead3ab0b8c4a35f09

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1762ccba17, 0x19f3306420]

def area2 : Nat := 0x4041010004000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F2578

namespace Seven.GateStar.Bank

theorem r035313543 : AllLabels ⟨0,3,5⟩ ⟨3,1,3⟩ ⟨5,4,3⟩ :=
  Masks.labels Hubs035N.fits Hubs313F.fits Hubs543F.fits Hubs035N.sound Hubs313F.sound Hubs543F.sound Joint.F2578.complete.read

end Seven.GateStar.Bank
