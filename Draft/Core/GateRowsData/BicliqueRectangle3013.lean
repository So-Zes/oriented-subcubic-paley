module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs205FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3013

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs344F.chart Hubs205F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x666ac399707a02, 0x6a11e70b595a80, 0x6a5016b334c25f, 0x6a3087321ce604,
   0x6aadd61afd0e7c, 0x634e66eac87a01, 0x31d6a1cca215, 0x34f851cc7a02,
   0x31980b297a74, 0x6a71867ab49c3a, 0x33a7f3855a35, 0x5fae4560f44601]

def area0 : Nat := 0x97fc0be16740de16bc5ff04985df97fc1f736fe5ff96fe52a0248182171c40080bc47395ac54b11c246b80a85ff879c4d3

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3536b2b5163a, 0x348851d07436, 0x33780b855035, 0x3496b27d2c80,
   0x5ccc14c8e44602, 0x63cd656a008631, 0x62eac439d4722a, 0x69101549acc436,
   0x2d4600f87a23, 0x3526f275164e, 0x6850c721cc5400, 0x690dc541aca43c]

def area1 : Nat := 0x311d2599d7b0000000116351d2589c5b0000418000355d94e640904a202325e852e27f012097bc9fe35c656c9cea109

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a5016b22d0040, 0x6a70e451bc9c3a, 0x31e70ab4d65e, 0x30f73198b82a,
   0x3488b2a1366d, 0x2ac4fa1ca023, 0x31a71b74de2b, 0x3268e3294852,
   0x3367eb00cc28, 0x638a4452189c43]

def area2 : Nat := 0x6700000000130c000820c6d3800a08300006540308080004400000003ee33d829439fc8a80b1873f2300afe2128000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3013

namespace Seven.GateStar.Bank

theorem r133344205 : AllLabels ⟨1,3,3⟩ ⟨3,4,4⟩ ⟨2,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs344F.fits Hubs205F.fits Hubs133N.sound Hubs344F.sound Hubs205F.sound true 2 Joint.F3013.selected Joint.F3013.complete

end Seven.GateStar.Bank
