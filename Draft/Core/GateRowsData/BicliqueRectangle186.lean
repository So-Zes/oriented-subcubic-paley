module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs051FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F186

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs051F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1519e8e439, 0x1a33d1c8ab, 0x1722487206, 0x1ab2285010,
   0x1559846008, 0x18ebd5c828, 0xbb15651, 0x1ab3f4b239,
   0x166310e431, 0xbb12449, 0x1721c89203, 0x1ab498e430]

def area0 : Nat := 0x5fc0278fb9dff76ff9f716ffafbfeaeffffffeefbbfffeffedef77dfee3ffffbfef7fdffff7bdef7f9cff77ffdfdf7fbfef6ff3ddf7bfde7baef7fd7ffffffca6fd6bfbdeebb5fd6fffdef7fffe437ffdb8cd7f5bda03e06bdbee37bdca405dc4be2b4bfab9f6dfffbb8afdbf2eb37bddf7f98fdfde6fbdf76bffde3731dc435d0bdc3d79d0e23dbfef7fd2ff79eefbdff4ffffeffadfb4afef7bbcdff77fdf7fdffff90dfff6e335fd6f68

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31d7935c4420, 0x1a73912405, 0x1923b0e439, 0x1722b8c208,
   0x182bd95681, 0x18ea80f41f, 0x1499f8721e, 0x18abb1c800,
   0x192b1c7820, 0x19d3110457, 0x182adcd408, 0x196470b210]

def area1 : Nat := 0x9a638c6a009cd6beeafbe7f5a4b9d67110c44b0698d6f4698c00f00900000008020000022bfbfeb3d8c67bfbe9b3ef9fde92e779f0003cef982bece8abb9e763389a2733c802f02c942e23b98fe63f88710060084219715dc564015fe64185dd4691908534d7d7d77d4007f7f14c7003db659697fe7f797de4edaf9cfac72103effd96ff1f6b5fcafde7710ddae5c21ee752b0f67d88f862dfff4007779842fe9ee73f9aff7dc401dcf55b7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1974346e13, 0x192aa9147c, 0x15595c4408, 0x1619c89206,
   0x18dbb1240e, 0x182b3ca203, 0x1661c8ae0b, 0x16e1c8b250,
   0x1ab3456695, 0x195bd1561e, 0x33e722e81a05, 0x16e1c8c441]

def area2 : Nat := 0xb6de212ab4adb5b2c8090abca5b3b8cead2010263390069b312012126298ef03d818127bd00824218000120069200018b496d400080027b598444018247997ca5abd39e46693494fb96b6dc5b4b0cc5b4328089036d6d07601b927a00de43ed9d105beec040f49f505bdaf3758fce19ac824d2db2cdc21d02fd39b98c0001004c21b9aee63882ff2b800fd0bf00fe2bd02f109a62c000f6ae181b08c001e62f803400780350040005004001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1723110461, 0x1a3494e43c, 0x1721a89239, 0x1599a88006,
   0x1973510005, 0x1ab1f4200c, 0x1933315e78, 0x1652e8d449,
   0x19e3512436, 0x190bb0ca51, 0x1ab3e0b20b, 0x18ea64f40f]

def area3 : Nat := 0x5e74208500569d00015151a7729bca7f10e601828e6eb9baeea6f79fe00c4018005595420c020ca3f80fe43f001669938fe00d28fe21d8060081bae6a381205415b29500440054145218a6a29b000229a020b00b0a484acb69696d1292a217fb6dedb4aa00864afdafb8ad929e4a442080239293082c210000820f5ad240eda7463b9ae50b79a45a45f929255792f655904b648422008c425040000174904215a456b192af29c00024a8000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F186

namespace Seven.GateStar.Bank

theorem r001051243 : AllLabels ⟨0,0,1⟩ ⟨0,5,1⟩ ⟨2,4,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs051F.fits Hubs243F.fits Hubs001N.sound Hubs051F.sound Hubs243F.sound true 1 Joint.F186.selected Joint.F186.complete

end Seven.GateStar.Bank
