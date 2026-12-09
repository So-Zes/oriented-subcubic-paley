module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs143FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1031

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs143F.chart Hubs534F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0xc747200, 0xd59c8ab, 0x18e8e42006, 0xc887220,
   0xbb12449, 0xaace400, 0xd59c800, 0x1559c84005]

def area0 : Nat := 0xfff7fdbffffff7fffffffffff7ffebfffffffffffffff7fffffffffffffffffffffffffffbffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xaf0e408, 0x1ab3901003, 0x19f2ec2006, 0xb90e439,
   0xd5a3a39, 0xc755672]

def area1 : Nat := 0xa6fdfffbf7edefffffdfffffedbff73ed6b73dff7b5dfcbfea6fdbdebf7cde7beefdf7f7f65bfc33e96b73dce7904b0bfe

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| area1) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1031

namespace Seven.GateStar.Bank

theorem r004143534 : AllLabels ⟨0,0,4⟩ ⟨1,4,3⟩ ⟨5,3,4⟩ :=
  Masks.labels Hubs004N.fits Hubs143F.fits Hubs534F.fits Hubs004N.sound Hubs143F.sound Hubs534F.sound Joint.F1031.complete.read

end Seven.GateStar.Bank
