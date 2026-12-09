module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs351FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3037

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs434F.chart Hubs351F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18f294c250, 0x1732844e25, 0x1851d09236, 0x16f220ba39,
   0x156218de2c, 0x18d17ca016, 0x1a845d5036, 0x188180a001,
   0x142980aa17, 0x16b96ca224, 0x1a127cb224, 0x165284be3a]

def area0 : Nat := 0xf7dfdffdb7ec65b7f8416a137dfff19ecfabffaefff3ffd730ffd450965e1067ca4000bced080945e7393da56509efc505

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18f298a040, 0x1611bc4c01, 0x1a63050417, 0x188b08da63,
   0x188224a03d, 0x1a2cd21cca, 0x1379240200, 0x1a61804217,
   0x1a9bf1ae35, 0x165284f43a, 0x170af4ca41, 0x18c3293c41]

def area1 : Nat := 0x128acad00600038490d80000e42d96604c02002ca80006b7305d0a6833c3b7a62250c62d9d4ac4366b7b25d46d1255

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a5a993465, 0x34c6b8682e00, 0x3429c1bc9231, 0x16b9bc4802,
   0x1882205c0a, 0x1a38902e14, 0x1a12247216, 0x19bb991217,
   0x188c418435, 0x18b9d07836, 0x181250e836, 0x1a14e11636]

def area2 : Nat := 0x5310001ffd000132d00000005a54a105cd53bd02905b512d01045dc5493080010c19186411bcd6031cb000412d81b4

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x18d35cbe50, 0x1a5a98de50, 0x18b8f45c03, 0x16b9bc5617,
   0x1429405e17, 0x1732845619, 0x1a4ab4de31, 0x1a142cde36,
   0x1a12b53c36, 0x188c097c36, 0x18f1d0a03a, 0x170af4ca3a]

def area3 : Nat := 0x9e75258800020742640840261009001009902542958251659e7f82d026f8802908800067ec3ce209adbad7f909467ea81b

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a3c40ca3a, 0x16fa35123d, 0x156214de50, 0x156220cc5d,
   0x170b08ca62, 0x18c384de65, 0x189b29426d, 0x170ab5006f,
   0x1a2bb1a46f, 0x310280b83000]

def area4 : Nat := 0x410242a0108000096000059ac25a411024a094236e010800008209a204200400003edf65ba9a923108428c29ffe6128010

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F3037

namespace Seven.GateStar.Bank

theorem r133434351 : AllLabels ⟨1,3,3⟩ ⟨4,3,4⟩ ⟨3,5,1⟩ :=
  Masks.labels Hubs133N.fits Hubs434F.fits Hubs351F.fits Hubs133N.sound Hubs434F.sound Hubs351F.sound Joint.F3037.complete.read

end Seven.GateStar.Bank
