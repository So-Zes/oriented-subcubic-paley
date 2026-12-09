module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs315FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F258

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs123F.chart Hubs315F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1642590645, 0x1a03a49445, 0x197c1dfe77, 0x1aabd99c79,
   0x196465ce83, 0x1911f04418, 0x179258e245, 0x1952f12a83,
   0x183bb960a7, 0x1951f8ee55, 0x178a350645, 0x17cbb88a31]

def area0 : Nat := 0xfdeffffafe90b07dff7eafe7e8f7e9deb7df3fffbefdebfc619bda7ebdff37fffffffffdffdfff5fef7efe20510f669cb9d5fb756ecd91008e000040403f7ffffab7efe01db276ed51ba3ffa77bdd5afefffffebff1bfdbfdfee5fefefffedf99f3f9481994b29dffffe73fff7eec026eaa7bff7facfff01ef9dbdefdfff7ffff8040c75815effdba764bdb376397a4429d78786afff9abeefc3030c00000077a7edfffae6ffeffeffbafff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x195200aa06, 0x197b496475, 0x1903d1d211, 0x1872342206,
   0x1839dc5c22, 0x1792542e0c, 0x17531cf822, 0x1a24bd6454,
   0x197c1c440c, 0x174b39788d, 0x17d3395446, 0x147118480c]

def area1 : Nat := 0xff9667dffabff4eaf5430ec03ef8fbf3e82fff41cdfbf77fdf7bf6bddc5feba060d604440ffe9fff58a3ffd2ab568d2302fb2266cfbb36cb9720eca27475e700b77a7fef507dfac1814bfa7e7df3abff5cb370fd43f7fd219ffd004ef9f9f8e0395f69effff7fbdf9ffeffffe7675c5e5d1b7050bffb7fff3f7dfeffefdf8d1a7bbfffef8dff7fb4dbffffaf3ac1b306091800597844edd11b1a127c0000037bffbffffcfbe3421d3a70015

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a0ba4e211, 0x191235064a, 0x1791006e0c, 0x1671e4440f,
   0x1843b9b4b0, 0x197bac4611]

def area2 : Nat := 0xc142420c201080c6ad1a3e60006bf703cd993a4048d28b880810ac23d487081066002127078eb52c5080f203162468b0c0d202c69c16608000000000002050b002400c2051892284900e3ef5e0c34548100000a34202d1b0002018a7ed780ce9d3270003990e7ce9984b4bcb8ff4402546013a7aee000320a3df352e40430060ca34acc0274e9d400a4e1c79e0012800201281b47d780006ab9810000001060002014e951a209380469d307

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F258

namespace Seven.GateStar.Bank

theorem r001123315 : AllLabels ⟨0,0,1⟩ ⟨1,2,3⟩ ⟨3,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs123F.fits Hubs315F.fits Hubs001N.sound Hubs123F.sound Hubs315F.sound true 0 Joint.F258.selected Joint.F258.complete

end Seven.GateStar.Bank
