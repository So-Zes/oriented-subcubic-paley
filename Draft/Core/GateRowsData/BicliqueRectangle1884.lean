module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs404FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1884

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x65d0579acc4e1b, 0x69cfb481243e10, 0x67d21579643c0b, 0x652ec619203c08,
   0x689004c1f47e0f, 0x606f0599f4b20f, 0x55ea33d164601f, 0x65af436964780f,
   0x64cdb491107820, 0x688fb65a88ae0b, 0x5d4d14c2409210, 0x663217434d4c7d]

def area0 : Nat := 0x4c09f817fc55963fc0000000dff4474ccb735c50007b896e157c5100414421863c09210045a4120e59f162c5b0175c493

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x679037a2ec3c0f, 0x604ec499282808, 0x65ce2599e86017, 0x665057a240a818,
   0x61aec49144903a, 0x3457dbb09410, 0x65b25741e83e1e, 0x67d0b7a2cd3659,
   0x5f6ec409f49008, 0x652e84915c8820, 0x5c4d149a189210, 0x69d0559a303c18]

def area1 : Nat := 0x333920f0000ade1cd0000022836c0a68f5027b93095534a480001049000012f200dd3b0a6800804a090e2129dff421d109

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x688f5763512420, 0x64cf36a1f47810, 0x6a30374278bc1e, 0x65cb33d184b217,
   0xcb5e6d25d1203e0f, 0x6530079a88fc1e, 0x65b255d1e83e0f, 0x66d154c1f41005,
   0x5eaec409c4be08, 0x6a1467a2ec900b, 0x67d187ea40b20f, 0x68af576319244a]

def area2 : Nat := 0x808c410000802000025ff043643180de10d06781a480044b00002497cafe001915821100020c708c24d2000229ccafc003

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x69b057a2ecf44d, 0x65b05599646024, 0x6691576248c448, 0x67125729e8480b,
   0x624f45d8ec2e0f, 0x64ce9532486c08, 0xd41c4a24315c1601]

def area3 : Nat := 0x2002000000000000001082002709a0122100c22200a00322080001040290000000004d0040102029000000002258421

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1884

namespace Seven.GateStar.Bank

theorem r013404544 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs544F.fits Hubs013N.sound Hubs404F.sound Hubs544F.sound true 2 Joint.F1884.selected Joint.F1884.complete

end Seven.GateStar.Bank
