module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs424FSound
public import Draft.Core.GateRowsData.Hubs444NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3388

def table : Masks.Tables := Masks.Tables.stored Hubs444N.chart Hubs033F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbf97a652c0cc5022, 0xd1208e965a7d0a5f, 0x197ba5b4c55299c9833, 0xce1ecc54e244ba54,
   0x16daf54a99328881a0c, 0xcc5b6d548a2cfc5b, 0xa9cf04d1a894260d, 0x19bc399ccb6324d1633,
   0xcd9e0bc3b9784c0c, 0xd11f8d762ac4a82e, 0xcf608ea5399c5c11, 0x189bb9bcda51198b64c]

def area0 : Nat := 0x63041096be403000041115fc4ba124a5df16701bd96fc59510bc149042253f000008a242010814a6527062c959146c57f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcd620fe752346c26, 0xd3244de65278fc4d, 0xd121cf05f264a411, 0x1a23153c9142978ba54,
   0x19c489b6c758a54ee52, 0xcd62eea6c228ee33, 0xcde0eca4f1f8dc5d, 0xd1de0a5348dc4413,
   0xcc6470b4ca0d0425, 0xce662bd3c1604420, 0xcc6450462a0cd84c, 0xbfdaeb7331746c0d]

def area1 : Nat := 0x1ba000200a8dac94e00023ba2438000210c3ff02ca00200004d323085b418241001044ec30208491000059101005af

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x197bd97a994194c9a4a, 0xd3a5f0a6c2f56e2e, 0xcc64afe51248a41f, 0xcae24d86728cb019,
   0xcddb4ca4e228ca53, 0xd1dfef05f1489826, 0x17f3a98ab046a24cc37, 0x183b6daecb4598c9436,
   0x1a64de46da5f2c4a445, 0xd2594a53c198300c, 0xd267b0d83af4a424, 0xcae16cb59a08d833]

def area2 : Nat := 0x90ac40110000801280090026849112044e8022089093a84898b4c0011004000025a0010208800000001009062439a4e673

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd1e46e962a94c44c, 0xcc5e0cc459403013, 0xd3680e9529887e22, 0xcae26772f0cc520c,
   0xd31fcca58a94d85b, 0x19c45db2912c1508217, 0x1a4b297e78370642e0c]

def area3 : Nat := 0x1000000410000000010c0430004041010c0000048000000000001484530002010014c000910040000404003

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 392) hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨4,4,4⟩ ⟨0,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨4,4,4⟩ ⟨0,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3388

namespace Seven.GateStar.Bank

theorem r444033424 : AllLabels ⟨4,4,4⟩ ⟨0,3,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs444N.fits Hubs033F.fits Hubs424F.fits Hubs444N.sound Hubs033F.sound Hubs424F.sound false 2 Joint.F3388.selected Joint.F3388.complete

end Seven.GateStar.Bank
