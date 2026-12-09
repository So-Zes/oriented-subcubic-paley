module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs111NSound
public import Draft.Core.GateRowsData.Hubs142FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2858

def table : Masks.Tables := Masks.Tables.stored Hubs111N.chart Hubs003F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc855899a53561860, 0x84e04aa732221c60, 0x6086eaa4454e34, 0x99c7912702221c60,
   0x4e2c19a220a616, 0x4790c4d181aa27, 0x5b74a88b7cdc2c, 0x9c0b6aa8c3068e68,
   0x4e2dbaa4454e34, 0x5ca6eaa2a62234, 0x5354a7042cd060, 0x9cc7486733563860]

def area0 : Nat := 0xaa399c600114f001100405900000c1112400002b483a834699a2ffc512970098006491d2ac000021200100078dc128fe01

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x4e0e34d34e3860, 0x8dc8d19a84314e34, 0x6690c1c2fd9288, 0x8ddcb3c39bed824f,
   0x5a30e9a1a1824f, 0xa60e8db1e94d5288, 0x470dba54454e34, 0x98cf8be8e4d1be34,
   0x678bf4437e3860, 0x694e134472684f, 0x8fdfe988c9a2684f, 0x90c75126dd514e34]

def area1 : Nat := 0x240110000039c0c800000000430000124021000000240000f9454114d97705ce7cebf43c1011c08f0d73e704014817f81

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x5cb0263a990a4f, 0x8d552638da990a4f, 0x93171387042cd060, 0x4b71236d2dbe34,
   0x511328c1a1824f, 0x8e192888c1c5824f, 0x50a9c699a21c60, 0x8e0e318aa4314e34,
   0x55b50699a1824f, 0x9209ebe374d1be34, 0x61c6ea54454e34, 0x4e0cda54454e34]

def area2 : Nat := 0x20000000002880800100000043008202000000100010000008005b4114a5b8862202292a0de61a625a8a1084208120000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x43f2857348c027, 0x40aa6aa220a616, 0x535283b0ee2216, 0x40d0255181aa27,
   0x407458cb7cdc2c, 0x47edba54454e34, 0x6a09c701a21c60, 0x8d5a2888c1c5824f,
   0x6aad97f9c5824f, 0x4dadfa52990a4f, 0x498cdaa28a2234, 0x4dc438cd113468]

def area3 : Nat := 0xaa4d09393c26911e0388afec44b0eb410000402082100020010004004f8364824a0a880c001188d0000020800820241640

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x5bf52428d624a6, 0x4594d4d1811016, 0x82d6318aa9b4a616, 0x417478cb54dc2c,
   0x414a7aa1b8a616, 0x41eff5514daa27, 0x8e1cb1e38b062234, 0x5030c9a37cc027,
   0x4e2a0889811016, 0x82934e69c9351016, 0x9fca66eaa2a62234, 0x8de56815034a3860]

def area4 : Nat := 0x6098dd42410450200100470015159004000c0168000000d56c009900621100024200002010000001000040001006200000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x8d4bed58cd493468, 0xaf8ea047fd54a616, 0xb34780153c6cdc2c, 0x9b87c02a3ab9aa27,
   0x80534e6a91351016, 0x5313839c44c016, 0x8e2886d702221c60, 0x5a2a869a221c60,
   0x63cffa8a990a4f, 0x96cd0e81bc514c2c, 0xa15924833a828a27, 0x68f1938551be34]

def area5 : Nat := 0x1b009b022052901905001fdd8002000000000408221b40100b00b106521379488000800000000000220000000021613f16

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x5fee256464d060, 0x54f541c2a99288, 0x8eaaa9a639c5824f, 0x8e87c638da990a4f,
   0x8f06aff69b050a4f, 0x63c6357181aa27, 0x55ac6aaa20a616, 0x405444d181aa27,
   0x4d138811811016, 0x6051963a990a4f, 0x4d25f8626a8e68, 0x55e639a37e3860]

def area6 : Nat := 0x20800001001a20200040d00c0008029081210a0811004000aa198822d23212a75ae080022300a409882200228a0830000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x6aa7542ce0a616, 0x4047f4d13daa27, 0x80520631f4514c2c, 0x8346f38a90e11016,
   0x408cd9a1b4a616, 0x8048cc63aa828a27, 0x8d14ee38c1b8a616, 0x8ee8e3e54354dc2c,
   0x8d5fe75a814daa27, 0x8e234a93b3821c60, 0x487145fd29b26d, 0x5f2cd56528e04f]

def area7 : Nat := 0x40804020000b284640f8b652800017a071840002030000a883a88048150004208400000128000000000000000003fa8

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def hubs8 : List Nat :=
  [0x812426350348c027, 0x47ebf64ce20416, 0x8095e2ca99b4a616, 0x80554359c9351016,
   0x6966388981aa27, 0x540e896a221c60, 0x6724881b7d7c88, 0x9e2a0ae63c65824f,
   0x4fcfb4e181aa27, 0x538989c220a616, 0x442bf8dce0a616, 0x95c0667a94447c16]

def area8 : Nat := 0x20a004024806105980000fe649400482208292009034000008003104c001610b0010200000000000040000010000003714

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x4527d2da71aa27, 0x6390c64cd07c16, 0x81002d2aa8e11016, 0x805511b72cd07c16,
   0x808e29aa59b4a616, 0x4265ba22b9aa27, 0x478fb42ce09e16, 0x4032988a9cc027,
   0x805548180554a616, 0x8695afba93811016, 0x65073304e20416, 0x805c3147db48c027]

def area9 : Nat := 0x2e9bb9c28219cc3ab88b8fe5cf282001bcf2a02800c8080000000000000000000000000000000000000000000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x80474a04c1351016, 0x4e8a0a5aa1a634, 0x47ac61c37d7c88, 0x688aa3837e3860,
   0x4168580554a616, 0x40d524d1811016, 0x8089af033a828a27]

def area10 : Nat := 0x98420185901040b20701880000016100003c04080008a9e6a10a4003f0884209a20000400000010000020000c23f8a

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10)))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

end Seven.GateStar.Joint.F2858

namespace Seven.GateStar.Bank

theorem r111003142 : AllLabels ⟨1,1,1⟩ ⟨0,0,3⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs111N.fits Hubs003F.fits Hubs142F.fits Hubs111N.sound Hubs003F.sound Hubs142F.sound Joint.F2858.complete.read

end Seven.GateStar.Bank
