module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs423FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F907

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs423F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x100b5a4832, 0x1012e64832, 0x1024357264, 0x10a191804e,
   0x1392ae9e6b, 0x101d5a1e32, 0x10bc3d7264, 0x105b917264,
   0x11e06d8064, 0x11c89a1e32, 0xb75005c, 0xb3d0e5c]

def area0 : Nat := 0xffdfffffeff7dfffdfffffedfff7de7fff7ffdfff7fed6bb20001b683fa0f68eda6fe92da40003fa2b69afa2f697da4000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1024758064, 0x109ccd0e5c, 0x10543d804e, 0xce9005c,
   0xb74809d, 0xc599e87, 0x11c4210e15, 0x138ac87215,
   0x1013ae4832, 0x107474e415, 0x13f3e47215, 0x11ca80b823]

def area1 : Nat := 0xf75fcd9f1257de530504357140005f554c1f30fecbfb2c594fffffbffff7ffffffffffffffffffff7ffffffffffffeffff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x10135a4832, 0x105558d632, 0x133a148015, 0x10a1ae1e32,
   0x110d5a1e32, 0x10f1e5e44e, 0x1059e5804e, 0x11aa74e415,
   0x10439282c0]

def area2 : Nat := 0xdfb75bdc437ffda8277f9fe76098fff7699cda7fbdd537feda920002631bfe29cf3ff2ff98696ff8bfee00000006110000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F907

namespace Seven.GateStar.Bank

theorem r004011423 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,2,3⟩ :=
  Masks.labels Hubs004N.fits Hubs011F.fits Hubs423F.fits Hubs004N.sound Hubs011F.sound Hubs423F.sound Joint.F907.complete.read

end Seven.GateStar.Bank
