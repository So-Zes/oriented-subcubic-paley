module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs142FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2627

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs433F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x4d0dd30520d816, 0x449156c1811016, 0x4d0c8303fe9016, 0x82992c289d18d816,
   0x458da81298a027, 0x44e5d53514de16, 0x4cc606b1ae9016, 0x4d6d830518d816,
   0x62cd46094cd816, 0x85094a727d18d816, 0x4aad6899811016, 0x5826b9ab7cc027]

def area0 : Nat := 0x3543d19fe67d10fe67fd9ff6f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x4986a6fa8ca027, 0x4cb14531ae9016, 0x4d4c143c3e7434, 0x86d294527271aa27,
   0x4c915612229016, 0x42e8964bfa6e16, 0x5ac6428c0a6e16, 0x480d7a51a1824f,
   0x5366f6f5294a4f, 0x5126a60c327434, 0x4d0d63053cd816, 0x6751330518d816]

def area1 : Nat := 0x2196025219a86781988678094

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x4f289611ae9016, 0x450d46145cd816, 0x82a1b15611ae9016, 0x87d3936881394827,
   0x5144f61514de16, 0x4c2d388298a027, 0x8529efd6fa8ca027, 0x8321ea330518de16,
   0x48e89303fa6e16]

def area2 : Nat := 0xb282c20b202ca020024a0a00

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F2627

namespace Seven.GateStar.Bank

theorem r035433142 : AllLabels ⟨0,3,5⟩ ⟨4,3,3⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs035N.fits Hubs433F.fits Hubs142F.fits Hubs035N.sound Hubs433F.sound Hubs142F.sound Joint.F2627.complete.read

end Seven.GateStar.Bank
