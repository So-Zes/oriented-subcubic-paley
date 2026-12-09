module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs345FSound
public import Draft.Core.GateRowsData.Hubs503FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2048

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs503F.chart Hubs345F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb8cea3e, 0xd4a3638, 0xc715c70, 0xd55c0a9,
   0x1aa1c4561b, 0x1712b8783b, 0x1aa0e02c13, 0x1571c44207,
   0x171aa8700e, 0x1a91d4b03c, 0x1a946c7816, 0x1832a87817]

def area0 : Nat := 0xfffffdcfe5fffffffff7fffefebf7b2ffb7ffebffffffffffeef7bff4ffffff73fefb701ff6fffdfff90ffffffffe9fffffbfffeffedfffffbfffffffffff9ff7ff80ffffffffffcbffeefcbcbffffffffffffffffffffffffff97fffc07fb97fffbfee7fdf6e03ffaffffbffffffeffffbffb7ffffcffbfb3fffdbdbf7efe4357dfffffff6fffffdffffffffff7f7fb9fdbffffffffffffffff5dfca7fffbfffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aa3881403, 0x19d465c40b, 0x1551c07c14, 0x1750f01406,
   0x1571c44a21, 0x1aab88700e, 0x18e2a8e00e, 0x1570f02605,
   0x18cab8e00a, 0x18e2b8e20a, 0x1aa46c7007, 0x18d8f03814]

def area1 : Nat := 0xec10aa365fc076cfffee7fe02fe7080004b01eea764fddb80ff6bffdff2c0008c01dbaa603ddaec6bfff01ffffffbfed00b749a1a35fc07bb5ffffff603fdeecdffa30060a3446c9a00ffffb90fffc077a9ffff7fe03b042a8d97f011b3ffff9d180bfdda2365fc07608551b2fe00900f7f53da011b3c6499c0003441a2745fc01a21fffa7fe03fe72a8d97f004807bfa9ed00bf9e324cf6c01c21d92676803f842a9d97f01d827ffedff80

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1701d4983e, 0xc65c406, 0x1550f81e05, 0x1aa1c43e15,
   0x1aa274e21e, 0x1842a88e3c, 0x1a93800602, 0x1aa9c40c03,
   0x175aa80c05, 0x19238c7c0d, 0x18e1c0982e, 0x1711d8b038]

def area2 : Nat := 0xd001c0010000ef67f00a8bb7ff9bbf05acfff686feba5ef0000000000007dfe02fe4299efff9bff75b013ffcd5d82d00fbfeeff5d7f3fe001bfae96bbeff01ff75fdffffddff92f67fffe6efc96b3ffff77feebfbc057b2380500198b8fde0082e1a000499000067da1a780019d6ed013e400ce340009320000ed4ea80e341a2dda037c801bc69713be4105c029d100028001b5eccf91400762f7e7f120d3b00ad9f8807d9ff8f9e00867

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1549c00a01, 0x1a91cc1c03, 0x1aa1d43c03, 0x1731d45603,
   0x1a94647007, 0x1702a8780d, 0x1aa274e216, 0x1702a8781e,
   0x1a946c783a]

def area3 : Nat := 0xcfdbfde8e004a3f77825c24263660458016011937fbc1c00000000000000000fef5f80f200075dcfc071131bfd22c00b008dfffbf01fc000ebfff87e2011ffbe12e081203ff87e039808ff8100b800067fffffdfe6251fba002212008fd7fbd7c00000000000000023f5fef5f00000000000000008fd4e0970009016ef040048483b5fef5f00000009c10000128fd7fbd7c00947e8000b800023e538244002405ba000012008fd7fbd7c000

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F2048

namespace Seven.GateStar.Bank

theorem r014503345 : AllLabels ⟨0,1,4⟩ ⟨5,0,3⟩ ⟨3,4,5⟩ :=
  Masks.labels Hubs014N.fits Hubs503F.fits Hubs345F.fits Hubs014N.sound Hubs503F.sound Hubs345F.sound Joint.F2048.complete.read

end Seven.GateStar.Bank
