module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs015FSound
public import Draft.Core.GateRowsData.Hubs150FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F32

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs015F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18ea752c39, 0x1ab459f4e4, 0x1ab2c8c806, 0x19d248aa08,
   0x1ab33ce404, 0x18c3915607, 0x1842c95688, 0x172238c800,
   0x180a74e455, 0x172258aa2e, 0x1ab398f255, 0x1a7bc95a76]

def area0 : Nat := 0xfdbfd7ff5fffdbf7ebcffd0f801f3b72f8dfbff77fa1f8d62c3d64ff027407ff7ff6ffa7ffffbffeffe8d600008000000001a2458022706b01fc028010bfffffff59dffefcfff3ff47bfbfeefffffffdad5f825ab7f7f6ff59ff7ffe4bd7af3ff03e127cedcfebfefbddfef7f5ffe8e793ac6cfdbffffffbfebffd3bbfa3ffff7d1002400d1a0007f916008defae37f97f2bdfffbffefd73fffbf1ffcffc1ef47fbbf7fffffff57fffff7ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd211c15, 0x18eb908001, 0x1ab4047c0e, 0x1a0c798087,
   0x18ca908e02, 0x16b1d09c07, 0x19d238d63b, 0x19d490c802,
   0x18ebc95617, 0xaad0e40, 0x1521e4c804, 0x18e33cec5c]

def area1 : Nat := 0xf9d7dbf83f7698ff091c930762819a0007c41fdde297077ff21d77a34ffffc3f363db7fa035edf6034ffd660d000000c1d072407b6f3007ffdec041fdfededffffbff9a0328000000809ed159c01f14b7fb0bdc1fdfdaf4c0d887ffe60f120000c1f3e7cfbf69f9efcfe76380dffdded47fdbeeffcede0edff7373e00a306fabdff3c8deb430fc040c08804e0169e36281bf7f456b07ffffbf8000000000000b9ffed9bfefed3fdd0003fff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x199c75c2b2, 0x1499c88e00, 0x155a007202, 0x17d3c8e417,
   0xc759e5c, 0x1a43c99001]

def area2 : Nat := 0x88168cfb803e0000000000000202a3e7efcfe2bbc6dd0bc7b00028a0e20004fef5e08100022f591bc668f80005101440009fdc35785e6dcfef3f780d1e0000a28388000000000000000881e07fbdf3f80016407c00400000122e00f868d02000001ffe3cefdf9f3f8084037c2f1fdb8c02d3b801fee89a694407f1444ffc1da3fff180c000007edfb355e179be00000f81b47e4400034e203b9a227ca46017c20201eaf7cfe000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,5⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,5⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F32

namespace Seven.GateStar.Bank

theorem r001015150 : AllLabels ⟨0,0,1⟩ ⟨0,1,5⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs015F.fits Hubs150F.fits Hubs001N.sound Hubs015F.sound Hubs150F.sound true 1 Joint.F32.selected Joint.F32.complete

end Seven.GateStar.Bank
