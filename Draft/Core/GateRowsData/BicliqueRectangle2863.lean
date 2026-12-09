module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs111NSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2863

def table : Masks.Tables := Masks.Tables.stored Hubs111N.chart Hubs003F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6970e6caf8ec5a, 0xca2251173b95582d, 0x6711878a50fe5f, 0x6a33283348c65a,
   0x697006aa307a21, 0x67f047fa71225a, 0x697066cafd6a67, 0x5fee54298cb614,
   0x67f1a78a50ae53, 0x664f15aab0d235, 0x6512081ab0fe5a, 0xcf5d0ad2d0d4280b]

def area0 : Nat := 0xa20808090816e99a4b699ff7d0009000298eb58584bd8b2c8def4e29ecf5fbf34b7f7b66fc000621940516d0002bfe3fa9

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6970e78af90a3b, 0x630f14d250fe43, 0x6730e4a1d8b42d, 0x6712063270dc5b,
   0x5f2e74e14c5e0a, 0xd1e24f16cae90a4c, 0xc19e2cd5fa44dc53, 0x650be3e0fc6e2d,
   0x65b288c3c4fe43, 0x6650e6aa50da5a, 0x6890e78a712885, 0x67ee75f1cc7a21]

def area1 : Nat := 0x63101a0a096cd622c4db6f450000124069024a7184e2155e45c07a016d93fe40c91bfd2880100080060069e50006013fe5

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x67120752c54e7c, 0x670ff79a30dc53, 0xc69ceac319202c14, 0xd2e00d965ad5022f,
   0xca20cf3702b4fe58, 0x5fee65c2308c26, 0x696e153a70f85b, 0x68f38873c50a3a,
   0x6a0ff7398c862f, 0x6652889355505a, 0x58cbe3b1188821, 0x6970e6aaf8b42d]

def area2 : Nat := 0xa00809020080920941040fee8000000180015000003ce08939c56e13a00e001fc44501910600000000008e180009107e13

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xc69a6be428d41401, 0xce228f15c230ec35]

def area3 : Nat := 0x2100320000000000000000000120000000000000000800000000000000000000000000000000008000000a08000

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 392) hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,1⟩ ⟨0,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,1,1⟩ ⟨0,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2863

namespace Seven.GateStar.Bank

theorem r111003241 : AllLabels ⟨1,1,1⟩ ⟨0,0,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs111N.fits Hubs003F.fits Hubs241F.fits Hubs111N.sound Hubs003F.sound Hubs241F.sound false 1 Joint.F2863.selected Joint.F2863.complete

end Seven.GateStar.Bank
