module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs115FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2472

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x662f063a186e13, 0x67b2b85b2cbe26, 0xcf672783797c4e1f, 0x69af878218fc1b,
   0xb6d6ea02c1405813, 0xd1246f84319c480d, 0xcae46ee752dd347f, 0x608db339606e1f,
   0xcf5feb7351345e07, 0xd1e46d25b944381b, 0xc8e28f06ba182c0d, 0xcc9b6d85117c581f]

def area0 : Nat := 0x8249497128e497424c08400014d292984d302601bcb31e401000000008ac1252de45001000b710ca459728a0506024c003

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd35b6d250a652278, 0xcfdf0b74a9609e13, 0xd1257006bb0d0c33, 0xcf646d4539a44c0e,
   0xcf616c94d1fcbe4d, 0xcf657205b9b4941f, 0xbad8eb13c19cbe45, 0xc2db8cb359605e22,
   0xd3a7a9a46a087e26, 0x16da64ce582007c2610, 0x198b1944672709c3e17, 0x1883157e68318fc4c17]

def area1 : Nat := 0x803210c04280000400000142c31a00020080460517000a10d042018e0000082000094d08688400000218252018f000818b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x600c758a18260d, 0xc01b6c75ba642e13, 0xcfe00db63a989e0d, 0xd0df8a3449f86e2f,
   0xc51faf05b8dc5813, 0xd3a22c13c1083611, 0xbfde0b7269285e28, 0x1943e1bab72791c2612,
   0x17b36d0480329603013, 0x1a43d99686331605e1c, 0x616db65a64b02f, 0xcc5e0eb5119c3e0d]

def area2 : Nat := 0x908c0040000104946a00f0000512041811e802a00514884030a6800014604000840000000000030ac21008200201e68005

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd3622db692dcd043, 0xd1204d35c218ce1f, 0xd19fcda65a84ce26, 0xd3614ca35134982f,
   0xc8d7ea3318fc4c0c, 0xd31f0f465adc6a2f, 0xcae46db5b9a49a33, 0xbfdceb74610c3610,
   0xd25e2cb5b8cc5e22, 0xca1a6a04e1e0be1f, 0xc0588bf5298c8c26, 0xcf62f0d349605e08]

def area3 : Nat := 0x4340000000004001800300040060000301c4010288208194200204d44030004008083a0230048e29

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xc8da4c34f9e04c10, 0xd3a6ef05b934401b, 0xc5dfee73c10c5e0c, 0xbc14e9f3f9184c11,
   0xd1e6ecd46160441b, 0xd35e07829114260d, 0xcf6086d339844e1f, 0xb4d68953c17c601f,
   0xcf6089e3699c601f, 0xca246de512643e16, 0xc8d94b73613c6a13, 0xd1a2eda5ba54bc13]

def area4 : Nat := 0x14500000008088000010c000000200210001074004020808400000000000000024008400008c1068000002040000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xcf654fd4fa2cba1f, 0xcde46f66f28d120d, 0x193c39d4bb268c43607, 0x198c59e0a5502190045,
   0x1a3b2d7aa53410c4c08, 0x1a54399cbf48944943f]

def area5 : Nat := 0x2000430094000000000002000000000000000000080080000208008008000090600000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2472

namespace Seven.GateStar.Bank

theorem r034443115 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs115F.fits Hubs034N.sound Hubs443F.sound Hubs115F.sound true 1 Joint.F2472.selected Joint.F2472.complete

end Seven.GateStar.Bank
