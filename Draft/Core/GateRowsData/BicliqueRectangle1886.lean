module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs405FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1886

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs405F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x352702a9503b, 0x354a8470ec38, 0x3198c3955270, 0x3558e3895aaa,
   0x31c71244340f, 0x354a9c6d523c, 0x33e92aecec75, 0x2f555234fe1f,
   0x2e05494c7829, 0x31c71354e02d, 0x3558d9c4421b, 0x3528f3895253]

def area0 : Nat := 0x9ffc6bf6000051aa20100a20100a558b1a0c0d7ba4fece277f16a452f563c7dfbf760df9b5f5e7ddbb5efd02548a72e0c86bf566c4bf36f4bcf3b32addbefffaefd98d0d6f0d9d1aa4c7ce9f366c69f5fee3dfa3a20479b1afd8000146a880402880400b5e2c687435ee93fb389dfc5a914bd58f0f0a37d9bffed7d7bff6effff4095269cb83a1afd5bb32fddbd2f75edcebf6f06dcbbf667434bcbe76fff31f3afed9bbb7d7fb8f7e8e881

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3528d9d47021, 0x1a8aa8e01f, 0x326689f0400a, 0x3546c9c4b63e,
   0x2f5789102808, 0x33e82bcde059, 0x31e72aa8e214, 0x32a8cbe09210,
   0x2f6552652420, 0x31049a04fc10, 0x325739e8b00b, 0x32e82b803c18]

def area1 : Nat := 0x1bd781488e4808c0237fb6037ffde28025ffb007f419f9a940c11804600800feeffd1a7fc048015af00018b8e38d9ebd2def1eae6e835a020c4812a54047f1622cdbfa7af9dad7c84d5724546debd5a9dfbc0fffffc0011e068d10146f0c8d080000001380009005ff67d0127a0004010000668547ead3000008eb20056bdd68c2912634a83006a24e908234147f9020dbf803ba4788083e17fbc32b5ead21f6b371bdff8d6e9cf0249297

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2f3631f0e23e, 0x3557aab92220, 0x32e7a2ecfa78, 0x325551c4420b,
   0x3297624ce249, 0x33d81acce03e, 0x32e81b8cb21b, 0x2e062299243c,
   0x3267db892449, 0x3558e415543c, 0x3184914c8603, 0x32e86acc6017]

def area2 : Nat := 0x8090012201000146002020400000885000000db040ed58000000000000000000328dda025e5fd7452efe02f488d2c10144010a1568c01234c0e9a520970c25f56ed04832ed8b3060d961b14a1402100524e289120000000040000000023028c00000000620103100003402d000000089a23e8d00045a2a0005f40ce7df011268001571d181000003181060f08081eac5e05e008046a01a36809e3ef80ab5d12317bc000140008d2634969

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x32e82b8c5014, 0x1934715c71, 0x3528940cf03e, 0x2fd7a2ece221,
   0x3268c9288613, 0x33e771dce259, 0x31c3d0f45a14, 0x3559b3815c6d,
   0x3195d2cc7013, 0x32e59a70e026, 0x18e38cea3e, 0x18cb887006]

def area3 : Nat := 0x3c2005600000000000000037a8013f580012caa07fce000416800040000001c012b60000040011ab04ec82c08858a480d79506ffec40003400952814001a0025501000234c8df82040c3c587460110b3e1068300017802035d8025d6cb48c02880d1bfface7c4980017407585e000080000000020d3e68dc239fe93f06fe13b648b923d0b203000d0839b32044994a95e057146bd043424d7719d827f085379efe3fd8046c4cdd82ce880

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x18e3d15270, 0x3529c438ea3e, 0x35238930520b, 0x338944655a20,
   0x32e92b80f40a, 0x3057a2ec7014, 0x33e599c0b221, 0x2fb719c0b43c,
   0x2e04c1f0e23e, 0x32978b88ea38, 0x67d19541c0421f]

def area4 : Nat := 0x284894600041fe36380837c12001b806e5ec108002868800000000000214a000330001b81042758ac78d0344d8d1a6ee6c81a2a43c51100042800a74b41e122159ad40031d8c1221604880464fba7030a04081024c01a2078800015bf80060015f08803664fb87806c0008480000000008042012ae181ea800000480564912344db3636699b807020dd1f10105f142cd68d0167841a76080761d3e7848e580233f791ee9c042ed0725480

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,5⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,5⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1886

namespace Seven.GateStar.Bank

theorem r013405111 : AllLabels ⟨0,1,3⟩ ⟨4,0,5⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs405F.fits Hubs111F.fits Hubs013N.sound Hubs405F.sound Hubs111F.sound true 0 Joint.F1886.selected Joint.F1886.complete

end Seven.GateStar.Bank
