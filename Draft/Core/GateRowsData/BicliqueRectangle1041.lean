module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1041

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs234F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab475c8ab, 0x1ab390e401, 0x1ab390e639, 0x1a8b915602,
   0x1ab470e43b, 0x1a9c74e439, 0x1ab475266a, 0x1ab475c49b,
   0x1a99c87205, 0x18f3915672, 0x18eb98e404, 0x1aab85563c]

def area0 : Nat := 0x15e72e727cbfff3b5bfffffdc1facbba892bffebf8bffbffe55652c7a24b7fdaffbfbffffc1cbcb3c848fffdad7fffeffe467f4e52583ff53b1bffffffd4dbc21e8dafffc2d2dfff7fd17afa6ea38bffb89277fdfffc579cb9c9f2fffc296ffffbf707eb2eeb2cefff8ee2fffeff95594b1ecb3dff632cfefffff072f2cf2923fff4917fffbffd19fd394966ffd4204fffffff536f087bbeffff0b4bffffffc5ebe9baeebffee249fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab475c801, 0x1ab4759aab, 0x1ab3e4e439, 0x1ab4755639,
   0x18eb90e439, 0x1ab390e43b, 0x1ab2ace404, 0x1a9475c639,
   0x1ab4755072, 0x1ab2ece408]

def area1 : Nat := 0x939d1ac75c55f53b71df66b7a4bb46b1dff7a6cf787ffcfff92ed09571e7effafbd7fd4f7e0c76739aee7b6eedf6fbbbff939d5bd67b95ffbb7cfffe6fe4c3631db79f3feedb77fdeb791ad9ee75e57fd39a5eff6ffe4e74691d7157d4edc7791fde92ed1ac77fde9b3de1fbf3ffe4bb4255d79fbfebef5ff5bdf831d1ca6f29edbbb7dbeeeffe4e746f59ee57feedf3fef9bf930d0c77de7cffbb6ddff7bde46b47b9d795ff4e697dadbff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨2,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨2,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1041

namespace Seven.GateStar.Bank

theorem r004234111 : AllLabels ⟨0,0,4⟩ ⟨2,3,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs234F.fits Hubs111F.fits Hubs004N.sound Hubs234F.sound Hubs111F.sound true 0 Joint.F1041.selected Joint.F1041.complete

end Seven.GateStar.Bank
