module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs301FSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1325

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs301F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5f0eb532449422, 0x67707792dd240c, 0xcb1dc964199cc458, 0xd05748e2a144541f,
   0x610f05e1e09e0c, 0x68aea4ca348e0c, 0x66afa6725d1c4c, 0xd0644e96e36c8e13,
   0x6549548200a80a, 0x68d41823a4941f, 0x5dc9947188aa0c, 0x664ea3b91c4010]

def area0 : Nat := 0x9634c83961ed07300c4828228082020a0088020082020ad870628108562c58110051090420180120c40144241080208401

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x682eb5ba444211, 0x658f6752008c13, 0x5f4f04a1e88e22, 0xcf248eb3b9a8460d,
   0xcc9d477238b03810, 0xd0646f03e1244410, 0x680f0591b4b011, 0x64ced741e4860c,
   0x650fa73a449422, 0xbcd2c8d45160641c, 0xbd5e495401608013, 0xca1f0e94811c4c22]

def area1 : Nat := 0x100839c0e70190542c401141430c100459154281040000000000048500000001f046c59004641000018002104859004000

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x66d2c75261063f, 0x67f06782f0f20c, 0x65f2458230b413, 0x66523882c49222,
   0x660ee58a389413, 0x5e499471acaa0c, 0x679077a2e9620c, 0x652e9491283c13,
   0x646e85e288f207, 0x5f0f2489648e22, 0xb2d328d208b84e08, 0xc9dd6e96ea3c9413]

def area2 : Nat := 0x224010000008520c000042040104210820002401100640904040000406002a028000000200204208080000000040610a

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x658f8659e0980c, 0x5e69947188b00c, 0x67708782248e22, 0x663065a9dcb21f,
   0x60eee6d2c0f20c, 0x658e9469286c0c, 0x654f67433cee14, 0x664ee5e1e41e0e,
   0x67aa1489604622, 0x67f30772c4b413, 0x6652458a489407, 0x683035d2384a0c]

def area3 : Nat := 0x4001c0271040213105c02400002100000217104c02000112020029220008900200a90200080000008b0280001220000

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x5d093471e0860c, 0x66ef5751e4a20c, 0x5f6ee3c188b00c, 0xcca47045a9242008,
   0xcee46ec471244410, 0xcfddc912d080380a, 0xd05d8b7471501407, 0xcf93e8e2a088360a]

def area4 : Nat := 0x10080000000000000000020084400000a20400000000000000000920800000000820000002900a881

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨3,0,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1325

namespace Seven.GateStar.Bank

theorem r011301415 : AllLabels ⟨0,1,1⟩ ⟨3,0,1⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs301F.fits Hubs415F.fits Hubs011N.sound Hubs301F.sound Hubs415F.sound true 2 Joint.F1325.selected Joint.F1325.complete

end Seven.GateStar.Bank
