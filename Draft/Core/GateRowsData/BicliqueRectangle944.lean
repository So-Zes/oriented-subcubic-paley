module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs051FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F944

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs051F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab390e439, 0x1ab475c803, 0x1559c87805, 0x18eab87202,
   0x18eb915c72, 0x1ab471563a, 0x18eb887206, 0x1722acea3e,
   0x1ab38cea39, 0x1ab4715439, 0x18e38ce43e, 0x1ab4755272]

def area0 : Nat := 0xfffffdfff3dff7fbeffdfff5edbf77eddefffeefff77f6fbbbae77f9bee8fbabaef7f93fe3fbfee3ffafbe7ef8bde7ffbfc63579fe63d5ad7ebd7adeebef9ff66f98bfa6ef9bfe6ef9adeffe9bfebfda7feeffaffefffffff7ffcf7fdfefbff7ffd7b6fddfb77bfffbbffddfdbeeeeb9dfe6fba3eeaebbdfe4ff8feffb8ffebef9fbe2f79ffeff18d5e7f98f56b5faf5eb7bafbe7fd9be62fe9bbe6ff9bbe6b7bffa6ffaff69ffbbfebffbf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab4759aab, 0x18cb90ea06, 0x18e1c87c03, 0x1a9465c8ab,
   0x18e2b8e401, 0x1ab474e439, 0x1a94755c38, 0x1722ac7a06,
   0x1722ace23d, 0x1ab43d906b]

def area1 : Nat := 0xe39f9cfd09f9efee8d52566ba90bf92ddcf6f29709fd2d909fe6fe9bfe6deb3feedf3bfeeed29da2f98f582f68b5866bbbd6afbfbfebf3dfaf69ff77fef5adb387529c6b6209ffa6be9df7698ff52fdcd98675cde6378e7e73f427e7bfba354959aea40d842671984000038430003f9bda6ff9b7acffbb7eeffbbb4a768be63d60bda2d619aeefda3efcf5afdf5e2d25fdfffbd6b6ce1d4a71ad8827fe9afa77dfa63fd4bf73e619df7798f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,5,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,5,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F944

namespace Seven.GateStar.Bank

theorem r004051111 : AllLabels ⟨0,0,4⟩ ⟨0,5,1⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs051F.fits Hubs111F.fits Hubs004N.sound Hubs051F.sound Hubs111F.sound true 2 Joint.F944.selected Joint.F944.complete

end Seven.GateStar.Bank
