module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound
public import Draft.Core.GateRowsData.Hubs442FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3239

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x400728cb9aa803, 0x400d88c8ed5405, 0x40052551daa803, 0x8e476328ed4cecaa,
   0x945c0ab64d523c38, 0x554e43b5463638, 0x4c6b83ab9aa803, 0x40cd88c8ed5405,
   0x40a52551daa803, 0x81c1cd1a8aa8ea03, 0x41154778ed5405, 0x40f192b1daa803]

def area0 : Nat := 0x10920002094421d0bf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x9888ea664d523c38, 0x2e556d463638, 0x800106c8cb82a803, 0x801b041550e23206,
   0x8101052aa1c15405, 0x45d0c3abb40238, 0x56c9055b980838, 0x8c9822c0cc65c638,
   0x800c4b83ab9aa803, 0x80212ab96b963206, 0x830013f71c647c05, 0x8016956818ed5405]

def area1 : Nat := 0x200240044101001106a06ac2d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x84401201f2a8ea03, 0x802611d579daa803, 0x802a71e732a8ea03, 0x400aaaa3963206,
   0x8023cad1ed51c606, 0x8008838aa4655405, 0x802a6ad39c647c05, 0x9cce03d8caaaa803,
   0x4ec721c39aa803, 0x47639701cd5405, 0x5c8ab380f63206, 0xa20400099c65c675]

def area2 : Nat := 0x4580c6a27402c65215f4000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x69d5456bbe3638, 0x4e10c3ab9aa803, 0x800bb403a8063638, 0x5ca721cb82a803,
   0x980200059550ea3e, 0x4714a1f1cd5405, 0x20471d44ea3e, 0x820ec5c289c15405,
   0x47c02871d5c638, 0x800eaee380f63206, 0x476e4390e23206, 0x4723e3ab9aa803]

def area3 : Nat := 0x15671bb0448aa6e0080002008

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x4e4e31f1cd5405, 0x47275718f63206, 0x80137023ab9aa803, 0x80020c271c647c05,
   0x85441271f468ea03, 0x85483403a8063638, 0x2018d38cea3e, 0x8c64d221f2a8ea03,
   0x88c209771d447c05, 0x468025f1d5c638, 0x86010f73aab1c606, 0x844e4f31f468ea03]

def area4 : Nat := 0x8d8068810827b08000820000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x830727d71d447c05, 0x861c8573aab1c606, 0x63470aaaba3638, 0x558e08dd555c70,
   0x4012d8c8ed5405]

def area5 : Nat := 0x200208000000020210000349

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F3239

namespace Seven.GateStar.Bank

theorem r233334442 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨4,4,2⟩ :=
  Masks.labels Hubs233N.fits Hubs334F.fits Hubs442F.fits Hubs233N.sound Hubs334F.sound Hubs442F.sound Joint.F3239.complete.read

end Seven.GateStar.Bank
