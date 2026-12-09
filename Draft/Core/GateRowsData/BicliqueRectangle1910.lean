module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs443FSound
public import Draft.Core.GateRowsData.Hubs505FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1910

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs443F.chart Hubs505F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34e812f8940a, 0x5a8a7329802c01, 0x33f86355608a, 0x3288ab250a11,
   0x604c12a13c480a, 0x69af4531dc2e14, 0x3364a1a0b60c, 0x66912489287438,
   0x6650436974781f, 0x32a65288762c, 0x68b02770f45c0b, 0x68b0e489684818]

def area0 : Nat := 0x6419d0f3a2e1051a6e1050228e8bc4144193aef59f723dd0f108810d1eac609000209882615cf1c261ba14aa09e128c50d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x32f903718253, 0x345873a58621, 0x66d1277349120a, 0x5d4a73c17c3017,
   0x34570a18860c, 0x34991389a617, 0x6971373ab91013, 0x651105f1f02203,
   0x604c358230c027, 0x69d328ab550a5d, 0x2f96ca6c6822, 0x34b83a2cee5e]

def area1 : Nat := 0x484400004204804ec41b800000001ff36134ee40000002001163c8400000182470c5b4570c24016c11c204a4d555f28082

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34b83348a62e, 0x68af0428300803, 0x670e9742048c21, 0x67edf6e2c0b60a,
   0x68b0e739b8480a, 0x6229c409bcc027, 0x668e962250d060, 0x62ef673a7c5801,
   0x688c44d230de35, 0x34b86a991a14, 0x2cd531d0be22, 0x33278ac10c54]

def area2 : Nat := 0x21948323105970000cc734359ce2398595100d904141d4c70000292000200210620221080410808842010800001ac8210

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3405e9c4da24, 0x2ff6d29d185f, 0x68b0c79b485c14, 0x5fecd4d1e0a005,
   0x5f6f14a214180b, 0x650d93e194c029, 0x696a64614c5c21]

def area3 : Nat := 0xb8ec108000010900000000000000208000080200008848d2b020cc10114104941048010001451000104902088000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1910

namespace Seven.GateStar.Bank

theorem r013443505 : AllLabels ⟨0,1,3⟩ ⟨4,4,3⟩ ⟨5,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs443F.fits Hubs505F.fits Hubs013N.sound Hubs443F.sound Hubs505F.sound true 1 Joint.F1910.selected Joint.F1910.complete

end Seven.GateStar.Bank
