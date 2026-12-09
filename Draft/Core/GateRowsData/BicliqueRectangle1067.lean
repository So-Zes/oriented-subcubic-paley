module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs051FSound
public import Draft.Core.GateRowsData.Hubs110FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1067

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs110F.chart Hubs051F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x155a1cb839, 0x172290f208, 0xb750040, 0x1809c8aa09,
   0x1792587210, 0x1a43c8c801, 0xd5a02eb, 0x1ab200aa32,
   0xc754847, 0x1792ac8004, 0xc3ce455, 0x180b20aa01]

def area0 : Nat := 0xffeffff76fffffddaffc7ffff7bdfb6f94be72fefcdfaf9c3ffffffffeffffffdbfff7fffffbffbef949d67fefffffd884eeffbfffffdde7fffffffffb7fffffffdcfefbfaf60001bbfffedfff76fffffdffffdfffff7bfff7fddfe63ffffdfadd9eeeffef7ffddda7ffdfff7ffbfff7ffdfd05af8aab29aa9bb7efffffffffffe7fffffffff97ff7ffffdc7efbc0005d87bfffed5ef7ffdfdb7ffdfff7ffdfff7ffdfd977fdff977a55fb7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x172258b240, 0xaad0e40, 0xb3d0e5c, 0x1521e46402,
   0x185bc97239, 0xd59ba80, 0xd21568e, 0x16eae5528e,
   0x178b908e02, 0x17d33ce419, 0xb918079, 0x19233c8002]

def area1 : Nat := 0xfedfae2f3dedb2fe5efb3ffdccf0da5f7b73080000ffde2825ed77ff52457bd5ede79b5fe57b7de6c5b0000279a54977bfbdf5ef2fffeff6fffbfff3de6fdefffcb407ef8410acd6ff61cd10c0201a5b69aca63257c08829cd85b090880000000000fdf5ff7fffffeffffffff3fe7ffffffcb40fef8d387c95ff7bdf1af2fff8ffefffbffe7fe2fdefff8ff07ef89282c80bf6ffffbfafffefeefffffffefbeffeffffbc77efa38affdebfe

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a7c915601, 0x17d390f208, 0x18eb3cf232, 0x1a0bc8aa39,
   0xb752c40, 0x18eb3d1c01, 0x17d290f202, 0x1ab1ac8004,
   0x16ea58e405, 0x1a0b211c1d, 0x1a43ac8032, 0x17d33c8002]

def area2 : Nat := 0x5ff17f65fd15f65f717f65ff97f616c80805ff00005ff07d477d9fe653098c44b19e5277d15e423080806f98a4257d08c2aee6adbef7ebb3aa679b7adac9d4ec8cb28aee69614e7a801f5d7de5d1078c5c317c51f7d55e4a004080e59680157d280100000000000000000000000000000000000000000000000009fdb7765ed1df69edb7f6ddda7b69ecb9061f53736d6d27f6aee2efabff05b2aeea7b63deaff69ec8b28aee2b721ef21b2

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1ab200aa03, 0x1961545e0a, 0x1ab43caa10, 0x196288f232,
   0x179270803e, 0xcb0d655, 0x16eae48001, 0x16eae50001,
   0x18eb590001, 0x185bc97201, 0x1921e48002, 0x1ab43d7202]

def area3 : Nat := 0xef3d989cc378cfc03728be734000e9338cfe73f98b0000acc0940410184004c00006081170410093004c000041810402408461e78555018eacf15fe1d61f7c47f818e06384701d40a280d2000008001ce043038e05300000f381ce063800800002409cd1e7c5552734bcc16705d41f7c45d273004816705d50a28eead9c3670f9efccb79cf6f259c2063b9afeebf9832d2000008219c267089c208219402d219c2000000008200002d20000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1a421c8004, 0x1a7b748005, 0x15ca38640b, 0x1a0bacc80f,
   0x1961e47211, 0x1961c8aa18, 0x1ab21c8e19, 0x196405001b,
   0x1923208e1e, 0x180a008e39, 0x1922e48e39, 0x16e990803b]

def area4 : Nat := 0x4b400000003ad24b42292eb48000eb4bad24b4000000000004b400000003ad24b42292eb48000eb4bad24b40000000000000002582f68910000035021403082f78114000005000000005fc05b4b6dfff7ffdefb7ffdc9a4ff5fff7ffdc00020001a49db2f56bf5edb7bffefd79df6ff7bf5efdfbfecc070002504840a0502f489602fcabd02988bf02f48000afc8050084a1009da0ff6b7dcdb7bfbedb7bdf49a4b65efffbfbc00000001a4

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x179334803c, 0x167a88f272]

def area5 : Nat := 0xd80000090036000002400d80000090000000000000d803600000000000000000000000000000000000000000000000000000000028a0000208082028a0a2828a00002080a2800000000000000000000000000000000000000000000000000000000000000028a0000208082028a0a2828a00002080a2800000000d80000090036000002400d80000090000000000000d803600000000000000000000000000000000000000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F1067

namespace Seven.GateStar.Bank

theorem r005110051 : AllLabels ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨0,5,1⟩ :=
  Masks.labels Hubs005N.fits Hubs110F.fits Hubs051F.fits Hubs005N.sound Hubs110F.sound Hubs051F.sound Joint.F1067.complete.read

end Seven.GateStar.Bank
