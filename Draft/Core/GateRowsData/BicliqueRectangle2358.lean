module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs341FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2358

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs341F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6910162a90662b, 0x69101642346625, 0x687016d359165d, 0x69f0f5da94c81c,
   0x69f0a642f44408, 0x62f08359703213, 0x5babe5e1acca52, 0x69ede529909c19,
   0x667165f2c0c819, 0x602d64920c6625, 0xbf14e8a309783211, 0x67116619908e10]

def area0 : Nat := 0x35090002509142490854245019824509100550994275098a2940100025090c2218a120c78d0c200008e2a682042358b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x697016b258b230, 0x68d2f6329cb01a, 0x62b0f6c300660c, 0x5a8c84fa2c942a,
   0x690da3f9accc5e, 0x690fe6b324cc2a, 0x6590e521e89c28, 0x5fcd84ba14b42b,
   0x69ec6361442a07, 0x680c85e1acb810, 0x680f86b2f1385c, 0x690fe51a0c6419]

def area1 : Nat := 0x628000142400000000000000108140000000000000000282a42e0021027f8b100e0010002522b20c38a4006009120c000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd2e2ebe411e8cc1a, 0xcde14da449648233, 0xc59ba9e439145a10, 0x3338b3210e2d,
   0x690fa7a2f8d618, 0x67d176cb58d62a, 0x675308b3e4bc25, 0x6872e80b74ca25,
   0x62ce96b2386a29, 0x6873e87b218007, 0x674fe6e914642d, 0x686ce642750e1a]

def area2 : Nat := 0x9004000220018a0a0448b020800000292c2000298a32800010001185520000042144001480084000140150000000000084

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x690f452a0cc847, 0x68f2289b210e45, 0xd0d4e6e2d8803210, 0x33a59190b81a,
   0x34f80b006a0e, 0x6872b7f3e94815, 0x5fed64a9545425, 0x69f0f5e9b0ba35,
   0x67f2253a1c6410, 0x68f206eaf0c820, 0x66edd619bcc852, 0x691226421c401a]

def area3 : Nat := 0x900000000200820000008820200800ae28200000000050416485e9872000000000020000000000048281001081c50

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x68ed6378cc5a1a, 0x680d6471b46629, 0x690fe67990bc1a]

def area4 : Nat := 0x803800c0000000000000000000000000000000200c0000000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2358

namespace Seven.GateStar.Bank

theorem r034341454 : AllLabels ⟨0,3,4⟩ ⟨3,4,1⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs341F.fits Hubs454F.fits Hubs034N.sound Hubs341F.sound Hubs454F.sound true 2 Joint.F2358.selected Joint.F2358.complete

end Seven.GateStar.Bank
