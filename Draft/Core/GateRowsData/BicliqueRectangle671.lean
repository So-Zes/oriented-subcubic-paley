module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs150FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F671

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs044F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17d3d47223, 0x14b1e8840d, 0xb3d0e5c, 0xd59ba80,
   0x180a91007a, 0x17d3794207, 0x1a4404b240, 0x1a43c94c20,
   0x16b200ac19, 0x1a2c04aa08, 0x17d3605423, 0x17f258f250]

def area0 : Nat := 0xb4bfdb7f3eecbbce3c5b49675964b6ff59d963edb7f7bfdbf0410494c36a09a16e85b412415f496f849006285b4430a5bef6bfdbfb4aec23cc34c23b6fdb6cb08fdbff5bfdbfb6bfd2fb69c494f3eecbb1ee8db732ddff4b6fccb3b7ac5b5f39edbff6bfd2fb4aec238a68c23b29cb68b08ec23ffefdafb6bfd2fd437fff34ac41014e0db79f74ffd36d2498f4bfdbfb5bf51dc43d75d0422c33ce7c5b4b9cd75db6df51fce6d53c852b10d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a233d5633, 0x1521e8f200, 0x181290f210, 0x18b278f20c,
   0x196499c82a, 0x1a433d484a, 0x15211c6625, 0x1ab400cc40,
   0x199c21de76, 0x167a1c6c02, 0x1a1be9ae55, 0x1a42585213]

def area1 : Nat := 0xc67f10d2248082024b18f00020da024a09ac63f18d824f19fc67f7df22596515b4f18f4b6f6df1a6b6dbc63f3dfc35f75de53710d6318b6c000310d44358c72da0108c43710de11734da6697df0219ef35d66d2384256d532c9f79842ada3c73fefba1196d70219f7d5946d2f4b6d6d53fe9ffb803bffb631be73a3596510209fff5b4c10c4b6d6513feb7db0239359634b6dbe53d8866318f6c0002d2f46358c73da0928c43fdaf6312e63

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1983c16449, 0x199a1c8a2a, 0x17f3584a1c, 0x18ea910033,
   0x16b320c81c, 0x180a00b838, 0x1742c46409, 0x14fa58a423,
   0x1792587015, 0x199c747832, 0x17ba90f25e, 0x17333d165c]

def area2 : Nat := 0xa28d4150d82dbb5454184001353d26c95950423185299bca3734f51d7ddddd7400710d5455d5775dd515f57f10dfd7fddfa08751d4012db9967e18c823a53d26c259f866318de6bfd2d734d4150000fbe1a4f10d55556542c38715514714d6159ef320800000002bbb0e18000010334d2ca031404021452082ab3a0850017ddfdf94414184000396f77c5195653b185398fc71320f10d5014c9301021080000040300c080852310df43fd8f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xc05d62a, 0x1843b16878, 0x16f21ca440, 0x1a8cd4aa07,
   0x196390561b, 0x1843913e23, 0x17d3c9687f, 0x17d11c4601]

def area3 : Nat := 0xa108000a00ac2308a0ca6b08aaceb0884293182ca6b0088c60000240000000059440200001651104021008200200000200210000000000000000ca610808c4308042021004a420008c6a008000b4dac231cf0000b08a73e908841914d2c22a0088029088000a00ad2300004b4b6da41216905b51082db6b08840100000000000000000000000000000000000000000000000000000240000040059c4420000165110c021018a04201000200

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F671

namespace Seven.GateStar.Bank

theorem r002044150 : AllLabels ⟨0,0,2⟩ ⟨0,4,4⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs044F.fits Hubs150F.fits Hubs002N.sound Hubs044F.sound Hubs150F.sound true 2 Joint.F671.selected Joint.F671.complete

end Seven.GateStar.Bank
