module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs053FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F950

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs053F.chart Hubs534F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x196a28a22d, 0x1952ec8203, 0x192b312a05, 0x19f3d90406,
   0x1762486202, 0x1aac156613, 0x19f2d4200f, 0x17ab18d449,
   0x1933a49202, 0x19746d661f, 0x1929201001, 0x1762309204]

def area0 : Nat := 0x2a72be3bbffd8fcfb9eeffff7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18a8e84208, 0x149a48920b, 0x191330c610, 0x15da402002,
   0x17624d1a02, 0x19b2089808, 0x1928f44014, 0xbb12449,
   0x1933a49201, 0x17aa489401, 0x15e2081002, 0x1929201003]

def area1 : Nat := 0x37dd5bf8420f3031cd1b8c0e8

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x15d9cc1408, 0x149a48700b, 0x15e2508220]

def area2 : Nat := 0x20000d4c010140004a0000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F950

namespace Seven.GateStar.Bank

theorem r004053534 : AllLabels ⟨0,0,4⟩ ⟨0,5,3⟩ ⟨5,3,4⟩ :=
  Masks.labels Hubs004N.fits Hubs053F.fits Hubs534F.fits Hubs004N.sound Hubs053F.sound Hubs534F.sound Joint.F950.complete.read

end Seven.GateStar.Bank
