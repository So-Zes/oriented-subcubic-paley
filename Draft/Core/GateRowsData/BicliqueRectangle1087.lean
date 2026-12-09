module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1087

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs134F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0xd19faa3, 0x18a9a83011, 0xc747230, 0xd59c8ab,
   0x16a30c7201, 0xaace428, 0x1a728ca219, 0xb0cd428]

def area0 : Nat := 0xffffffffffffffffffffffffeffffffffff77ffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffeffffffffff77ffffffffffffffffffffffffffffffffffffefffeffffff77fffffffffffffeffffffffffff7fffffffffeffffbfffff77fefff7ff7fffffffffffffffffffffbffffffffffbfffffffffffffff7fffffffffffffffffffffffffffffffefffffffffeffffff7fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab18c7204, 0x1ab3500801, 0xd18e439, 0x1559c86002,
   0x1868e44006, 0x1a73193601, 0x1619c8a202]

def area1 : Nat := 0xc6f13dece6dde71ed7fdf56fd109ff7ddffdbfc00044b50d6cff13dece6dde71ed7fdf57fd109ff7ddffdbfd2d344b50d6dbf51dec27d4e71ed73df53fd104c73d4ffdbfd6db12ed0d6d6f53dece6dde71ed7fdf56fd109ff7ddffdbfd41956fd0d6ffff1dfe66dde7bedfbdfd7fd109e73ddffdbff6dff6fd0d612d531c4a5d4c30e917df52fd1045f7d4fb5bd541912ec00014953184e6ddc70e91fdb46f91097f7d9ff5bd541956fc000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : (area0 ||| area1) = mask 1372 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1087

namespace Seven.GateStar.Bank

theorem r005134210 : AllLabels ⟨0,0,5⟩ ⟨1,3,4⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs005N.fits Hubs134F.fits Hubs210F.fits Hubs005N.sound Hubs134F.sound Hubs210F.sound Joint.F1087.complete.read

end Seven.GateStar.Bank
