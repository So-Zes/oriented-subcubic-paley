module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs505FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1849

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs344F.chart Hubs505F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69520531f4ec17, 0x68b1e7dbc46c27, 0x66ce53b128740a, 0x69d1e56a54e846,
   0x33f812791824, 0x670e2541bcc03a, 0x68b02770f45c0b, 0x67b228c2fcee5a,
   0x6a12f902a0a60a, 0x34570a18860c, 0x6a71e7b39d863a, 0x606e54da309e2e]

def area0 : Nat := 0x16b44006187bff00005299778410210282307b04001f7dfeb0000240487067140119cf505d2444030411673d004587ca73

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65110708fc2201, 0x69b23772f1507c, 0x65f206e2a0a630, 0x32f81304ae24,
   0x3105f198b411, 0x3066fa24c01a, 0x5d2e14d9d87621, 0x68f1c83c09702d,
   0x67ed5582308c1f, 0x5ce9c3f9182208, 0x328892889411, 0x3536d295105b]

def area1 : Nat := 0x802200a00008a2000328ee2c800022880824a3a00ac0022ba0000000126c1821942432a5aa650124a00890c0000a128182

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x62ae5469d07614, 0x604c14615c480b, 0x698943b1201801, 0x604e5481747a24,
   0x59a943a16c1804, 0x665125c1cca83b, 0x5a8a7329802c01, 0x5a294331202206,
   0x67b064e1dcb414, 0x6a11883ae0a62d, 0x34c541fc6c0b, 0x345772791616]

def area2 : Nat := 0x2be4af0328800000008600b502d0bba8000b2cc8f039a80c54010000086723d0800000409a000c0a5206491102612c321d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2ff6d29d185f, 0x62ef673a7c5801, 0x604a639950480f, 0x67120773956a3d,
   0x630df61218a043, 0x600de2a0b04c0a, 0x544772f09c3614, 0x5b4a645974160a,
   0x670e1440e8520c]

def area3 : Nat := 0xc21100421800040000860e290000000000040120a4441040082000002000a20441228000010002100410c29

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1849

namespace Seven.GateStar.Bank

theorem r013344505 : AllLabels ⟨0,1,3⟩ ⟨3,4,4⟩ ⟨5,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs344F.fits Hubs505F.fits Hubs013N.sound Hubs344F.sound Hubs505F.sound true 1 Joint.F1849.selected Joint.F1849.complete

end Seven.GateStar.Bank
