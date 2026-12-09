module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2902

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs030F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6730263288c65f, 0xce624d2501a46e35, 0xcde28d95fac8ce37, 0x68b006da80c635,
   0x61ca74a19c9c26, 0x616d54e0dc5e19, 0x6731469270dc27, 0x664ff6da9d0a5f,
   0x6970e80280c65b, 0xd1db6bf51219005f, 0xd36491275b193a8f, 0xc51cec63e1785221]

def area0 : Nat := 0x16347a9967f1cb863a5cf9fae79f522c08b941d52906b4080d3fe5be92fd5ff543f5cf57fc493573d5e792f74db17a45fe

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68914632990c35, 0xd121cd5692fc9a2f, 0xd2e40ff78b594e2f, 0x69b1463298d24f,
   0x6730b632954085, 0xd3e893b63b050a37, 0xcce4f0064af84c1b, 0xce650d24e19cb42d,
   0x695006c99c6e1a, 0x697126099cb629, 0x69b027fa98fe5b, 0x68f45813657e43]

def area1 : Nat := 0x471649b1450d4f343cc91072e4010534dcf36e4493145618e0f5a2bfc5e719e1e561279ffe5bd055442e0edc108c6e435e

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x650a23494c5e26, 0x673146da590c5b, 0x6731273afc6a1b, 0xd1204db532890a5b]

def area2 : Nat := 0x318c021000ec01210c842208c00000000002108000002c401800043000000001002000a00c00000000000000000a0ccc23

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2902

namespace Seven.GateStar.Bank

theorem r114030211 : AllLabels ⟨1,1,4⟩ ⟨0,3,0⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs030F.fits Hubs211F.fits Hubs114N.sound Hubs030F.sound Hubs211F.sound false 2 Joint.F2902.selected Joint.F2902.complete

end Seven.GateStar.Bank
