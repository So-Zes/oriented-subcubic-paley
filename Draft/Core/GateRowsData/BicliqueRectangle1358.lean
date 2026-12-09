module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs304FSound
public import Draft.Core.GateRowsData.Hubs410FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1358

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs304F.chart Hubs410F.chart
abbrev Covered := Masks.Cover ⟨28,14,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x879e849, 0x82a3e49, 0x889e849, 0x964f608,
   0x9ecb210, 0x984f408, 0x8516c92, 0x9f17608,
   0xb00d459, 0x944f408, 0x989da10, 0x8d86082]

def area0 : Nat := 0x6f7f0863b4dbdf4435886ff7c0002b49bdf5d378867f7dad66b5bdb72b5bffe4903daffffedb5ef7bffedfdfdafffdfef6

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x9883041, 0xa6c9620, 0x8a24c41, 0x92a4a08,
   0x9727c20, 0x8c9e808, 0x948f408, 0x964f408,
   0x9262e10, 0x9264a08, 0x9457610, 0x8c51e08]

def area1 : Nat := 0xf7be8a7aa6fce7c4379afffffb9ff7bfdeff31eabfa00fdeffda32cfc923f688022ce7821f248f9a000090a28e704a3fef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xa7c9620, 0x8c50408, 0xa548220, 0x93cf408,
   0x9ad7610, 0xa497610, 0xb757610, 0x9ecb220,
   0x849ea49, 0xa6dee49, 0x9ea4c41, 0x845d87a]

def area2 : Nat := 0xc2247fdc6ee3bece7e4bbdeff3dfd6ef39f10867bfc6ac3dc94a67bf924e7bc9ef70059e7e7bfc0163bd94a679f924e7bc

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xa092e41, 0xa4d2449, 0x8c5da10, 0xa0e4c41,
   0xa6e3e49, 0xc316c92, 0x82e3e49, 0x965e810,
   0xa8cf408, 0x8c62a10]

def area3 : Nat := 0x1ff7425671742577953cdfff5de54717f6d57d43487ff749512570050dc3005611ba5edfd40000003847735e37a1fd7495

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1358

namespace Seven.GateStar.Bank

theorem r011304410 : AllLabels ⟨0,1,1⟩ ⟨3,0,4⟩ ⟨4,1,0⟩ :=
  Masks.labels Hubs011N.fits Hubs304F.fits Hubs410F.fits Hubs011N.sound Hubs304F.sound Hubs410F.sound Joint.F1358.complete.read

end Seven.GateStar.Bank
