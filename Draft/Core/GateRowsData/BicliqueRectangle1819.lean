module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs312FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1819

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs312F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a91c47c21, 0x325599e8b057, 0x2ec491689220, 0x32e7a2ecfa78,
   0x1aa380f806, 0x32876264fa08, 0x1aac6d5c43, 0x1aac71c4a9,
   0x2c9572a47c10, 0x34082bd0ee54, 0x18e388ea46, 0x3556c9c0901f]

def area0 : Nat := 0xbe7c79f3e38fdabf3e783bf3ed9dbf7e59fbf7ed5fbf7ef879f7c7dfbf6ef9f3e66dcbbf245db131cc0f8f6edcbb322dcb8e64fdf073ec99362458f021cc893064c0932265899e2c7cf973e75f3e3e7df8f7efdfbe1efbd3e7dd9e1bfedefb48fbc9be0efdff62e4efb77effbb48e57f5bffdfbb26c01dbfae7c813297e37ebe1ca852a448950a100236c0cb9068d0f003cf823224c193024c8d90be6af5f265ebd7edda387fefffbfeefbf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33e82bcde059, 0x588ae48a30f83c, 0x2b33e0e0600b, 0x2e8572147013,
   0x171aa47814, 0x1a94715c71, 0x1a9c70ec38, 0x340702a87813,
   0x1551c0b403, 0x3368caa4781e, 0x354701d8e03e, 0x33e7a2ec7821]

def area1 : Nat := 0x5e78b84c4014845ef979e7c0003ffe97386d0e93b2ffcff6e00dd9bb7efffbe7add8007db5f1a64e1124fe01ffb345c8e856bd7a548b97ba6cc9dba6cfd10a00013260c28002000000050699004001d8f5ad57ff5c03f9aaf1755152397befe7ffd100f77addf5f446ee037ebffa08b776edfffdffffff0f13fef7d6e888efff5807fe4d0503a37efdfb772e4be6bd157efaaf44280004c9830a0e1830f1c1d408a2039d1523f7f7fffffd1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x35268a70f005, 0x2f84a248ae20, 0x352739d4781f, 0x3408dbd0520b,
   0x18e388ea0a, 0x1aab81523c, 0x171aa8e03e, 0x2f45d9e08c0f,
   0x3548e3355210]

def area2 : Nat := 0xff5ffe4d867443ffe9a21a3a2180f79b291d7b1910fd3ae7dcfddbc7ff6bfdf5befcc1dfb8455874d0ccdb0f9f2a34e143d4039fc9a7cb88e200400b1a33a58f9f0838025298fa866cc00850a14284047ef9ef47a3a2bd68f13297070fbce200ab83be63f5eba621e87433f4f98021f77d0abd7a74c673a91e3c720523521f123c3e7ca8d3850f500e5f260e0c0000c003ce8286021c2820e003081e0038f3ce100800e1c011ffcfad3ef8f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1819

namespace Seven.GateStar.Bank

theorem r013312111 : AllLabels ⟨0,1,3⟩ ⟨3,1,2⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs312F.fits Hubs111F.fits Hubs013N.sound Hubs312F.sound Hubs111F.sound true 2 Joint.F1819.selected Joint.F1819.complete

end Seven.GateStar.Bank
