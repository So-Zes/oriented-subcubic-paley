module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2661

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs443F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19d3751432, 0x2dd439385e16, 0x18b370c85c, 0x1a7c553a64,
   0x2dd359705826, 0x1642750e61, 0x3106b2f90e2f, 0x3368b3693a86,
   0x33a8a9ac3418, 0x3468a274d41b, 0x33a868c85e08, 0x3006b21c642f]

def area0 : Nat := 0x7ff8ffa8821bde0003ffdfff6bdaeff1efcfffffff5ff7bfe3feaffa683ffff00039fdbeeeada7ffaffaffefefefefffff7ffaffa0823ffe00030ddfffebda7efbffeff7fffeffffffe6ffabdae83fbdf0003ffdff7eb4aeffb9ceffbffdffffdbdf7ffaffa8823ffe0002ff9fffebdafffbffebfffffffffeffa7ffaffa603ffff00009f0fffeb527ffbffe3ffbffefffdfff7ffaffae83ffff0002ff9fffeb5afffbffebfffffffffdfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33a80bc1a818, 0x1a43213a79, 0x1a7b753a8e, 0x19d43d909b,
   0x316619904c10, 0x33a86938500d, 0x3136b1b8602d, 0x180b598064,
   0x34e64275002c, 0x3368ab711430, 0x33687bad8232, 0x2dd511909c26]

def area1 : Nat := 0x5554e3b821bdefe31dffff9affff6fbbfff7ffee7fff9bfff0000a2a821a5efe7bda4fedbfeef6fbffef6ffaa4fafbabea846273b00001cfe5b7e77edf7a7bedfffdfdff6e7fade6ff99576b2a821a5efa6bc75f2cbefef0ebefefbefa65fafbafff9576b2a00018c72309fdf28a8bc24a38b2afffae5fea1beffd56231b00005ef0003657184667accfa7ffdf6625dddc63c9957673b0000000e105f77e107b536103d5bdd76e7f8102c7d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3467eb51868a, 0x3484e9e0d428, 0x3368b3ad4464]

def area2 : Nat := 0x4db0060043136c058130009610800c40000000000000000001051554004001010514501051550105000229b8a68000000039d15560968a7a1971e703151d5239f0000000000000000005df1574047137c15d175019715d01c5000229b8a68000000029800020928a6a0920a60210084229b0000000000000000004db0060043136c058130009610800c4

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2661

namespace Seven.GateStar.Bank

theorem r035443141 : AllLabels ⟨0,3,5⟩ ⟨4,4,3⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs443F.fits Hubs141F.fits Hubs035N.sound Hubs443F.sound Hubs141F.sound true 0 Joint.F2661.selected Joint.F2661.complete

end Seven.GateStar.Bank
