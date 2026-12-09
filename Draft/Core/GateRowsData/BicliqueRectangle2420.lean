module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs404FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2420

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs404F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69101521acce4a, 0x6671664238800d, 0x6590f79138461c, 0x594a44aa08d615,
   0x666eb521382e09, 0x67ac8521383608, 0x610eb4ea006413, 0x602dd5921d062c,
   0x348879ac640e, 0x6590f79290fc1c, 0x69501641e44011, 0x602e764284f25a]

def area0 : Nat := 0x87fd08205204ff022e1bc025e5ca96d25bf946e5b7933e48b442d18b252c6bf1a0c3ff16dcb4b16ec5b75fac59fb7effeb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x675166ea90c836, 0x690d6532390e32, 0x34f642909c07, 0x69ed64d1e4541b,
   0x690c132154200c, 0x6750159164942c, 0x691083591c5c12, 0x602d659238481d,
   0x5ac9d3213c5018, 0x5acc0431906422, 0x674cf591908e1f, 0x69108439708a16]

def area1 : Nat := 0x82415ff379cc8604800b11429d6765b519ec6a1dff775d1f502614f70210000086500100014d541816dd0a6506542197f9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x694c8521e49c4a, 0x69f0f6b210ca1c, 0x602892a0c85410, 0x66b1683bd1ba87,
   0x69f017e3592a15, 0x602eb6ea910e1d, 0x690f76b3003815, 0x602fa321388a23,
   0x5babc400c81a09, 0x68b086e9acbe25, 0x675006f2e09c08]

def area2 : Nat := 0x9258000000052612424be129104116984be862a5b686f800190cd082b09a7734574771c27934594ac1928a29885f2eb777

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2420

namespace Seven.GateStar.Bank

theorem r034404454 : AllLabels ⟨0,3,4⟩ ⟨4,0,4⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs404F.fits Hubs454F.fits Hubs034N.sound Hubs404F.sound Hubs454F.sound true 2 Joint.F2420.selected Joint.F2420.complete

end Seven.GateStar.Bank
