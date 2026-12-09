module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1783

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs234F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x186bb12408, 0x33e7ebd1cebb, 0x1a9454e23e, 0x18e3893675,
   0x32e7a1e8ec28, 0x3538cb359693, 0x32686bb1a820, 0x19f495c4bb,
   0x33e82bd0ee54, 0x3268e355a849, 0x354703502006, 0x32e92b80f40a]

def area0 : Nat := 0x2b780000003fff0573eff77dcafd00010c67ff6922acaecb63bf14510001b3d45f7fffc71caff00010c2afbf55dbfff8e71afd41143133ffc44fbbfe4d48634100000cf3f14fedff5b523880000002bbfe53fe7b24980d421800006f788443bf9ffe03508204319b7926d8bee77d84b028a00006de49f43add9f70000ad04309bff25b17bf67984b029a10c46ffc1966ffdaff00008920001ad7000cbf75edc000239c0006ef48236ffdbfe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3547ab9d5a51, 0x346971c05016, 0x3557a9a8b449, 0x3547a9d42008,
   0x1a946ce238, 0x3057eb805818, 0x33685b8c780a, 0x3198c3955270,
   0x1aac6da8ae, 0x3558dc5566ae, 0x35281344e204, 0x354933109208]

def area1 : Nat := 0x80000003943adc49459fc3de40000000650f0bf96b533bf6f100125039e2e3bede0458f8bc0000000248fb6d6414308d60900504129a5e7b5004dea99440000940250e9e12515352e4980000001962c2bf524d78fdf78400000000a000000ed883694002000802789f8fe20096db54410000618826a3bae12bc0541040009963e08c3ed0411da74030002618802e08a4caa40101000108de209a832a842b02684200026599a61249e92fa4d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18e38cea3e, 0x1a6b895075, 0x35071aa4501b, 0x325701d47024,
   0x1aac6dc0a9, 0x18a2a4ec3c, 0x3053d1647028, 0x35492b815489,
   0x19b3b18608, 0x1aac715c70, 0x1aa380ea3e, 0x355551c43e0b]

def area2 : Nat := 0xa004bd02282403bf28ce8a0828a23d838b0000639a9e80820a68ace0d000c02350eff2ac8000218a29a0680cd7abbc7920a00eef8d20240212aeff0d001a023783da0680a593bfc2920a680a400003e000800ac9e48aa0145082ab98c218d4777153480820040452c084273c14d092c1db034027b00003cf1a21a0888208022da30002a291402ea31db234bbd2c000bcb1751b68c0100d22da20861f3d54d6d2b04128030fb00001452700

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3548c8e04e13, 0x19b38d523c, 0x1aa1c47c03, 0x1a946d523c,
   0x1a94715c71, 0x31e551c0300a, 0x33e8abc4ec3c]

def area3 : Nat := 0x50200008268000c12000002c90c2000249844330da002208a424c4001000108802000002c910c4800000000209a44340004145200100000083681088228008100248a000104800000005639082100110c000000000004000ca209a000304800000b2410028a926110cc36800882290111ca0400042200c00000b2443029600000008a6910d0001051080040000022da042208a002069092280004120000000150c0a684004430200

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨2,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨2,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1783

namespace Seven.GateStar.Bank

theorem r013234111 : AllLabels ⟨0,1,3⟩ ⟨2,3,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs234F.fits Hubs111F.fits Hubs013N.sound Hubs234F.sound Hubs111F.sound true 0 Joint.F1783.selected Joint.F1783.complete

end Seven.GateStar.Bank
