module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs024FSound
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3030

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs434F.chart Hubs024F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x124ca0a87f, 0x12a251dc43, 0x1394aca87f, 0x11ca65dc43,
   0x1621dd7043, 0x13d48a7e7f, 0x12c97d9a94, 0x1723e0eecd,
   0x1264759a94, 0x122b2dec7c, 0x11c9fa545a, 0x11c8fd2af1]

def area0 : Nat := 0x200b04d00016710000000f920000000080000012408020000fffff7fc00bf7f30e62fab0ee802cdb0c39bdff461fbec000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x11cbe27e7f, 0x1434ad7043, 0x1199d5c65a, 0x118a45c65a,
   0x14db54f85a, 0x19b14de27c, 0x18092aa494, 0x156d1ca894,
   0x2496e1a654b8, 0x12c136a494, 0x18e92aa494, 0x12dcca0cb5]

def area1 : Nat := 0xee8bce2da41f809040002ffcbe923f49cc0fe4aaa2fe81f90002ca7ca7b29b822c00092ae4a7ca7e08b030842092afffb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x100555780a, 0x10046e8014, 0x10320cb40a, 0x1372ae5043,
   0x1752452843, 0x14a3a67e7f, 0x1021f1780a, 0x1011f9780a,
   0x100bc68014, 0x15ea6e8014, 0x10220d780a, 0x1022deaa0a]

def area2 : Nat := 0xda0becaffcad73b53fff0000ec4effca40bffc38e0040b6800021ff873c00000034bd8fbe1ff00025bd00023ef873c000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x126251dc43, 0x1839a67eb8, 0x134ca0a87f, 0x12f1691a0a,
   0x10a390f80a, 0x1108e5e214, 0x10892a4421, 0x1002fcf80a,
   0x137129d214, 0x103968f814, 0x118bba7e7f, 0x139500a87f]

def area3 : Nat := 0xbfffbff6194edfab7e39f0000ad72110ed78e7fbbf639efff1843a5ab1cbe79186252eb84fe7e31c36191cd2803b84c000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x15f13654b8, 0x2313bb4aa494, 0x1111691a0a, 0x1061f1d214,
   0x108bc49421, 0x125136a494, 0x1532a2447f, 0x15e2a9dc43,
   0x100cf63614, 0x10148d5c21, 0x1813ba7e7f, 0x20818bc95c21]

def area4 : Nat := 0xd1456285146408d17542d000145d104600940b44215147f68000310d59652485574a78802535c0963049410300d800f00f

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x200289e63614, 0x1001324421, 0x1008fe4421, 0x1752a9dc43,
   0x156c517043, 0x118bc55c21]

def area5 : Nat := 0x24e034880410052de40000002359000192d44b412c24c0b68000000007e000086e800040041f8000210c86ea0980000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F3030

namespace Seven.GateStar.Bank

theorem r133434024 : AllLabels ⟨1,3,3⟩ ⟨4,3,4⟩ ⟨0,2,4⟩ :=
  Masks.labels Hubs133N.fits Hubs434F.fits Hubs024F.fits Hubs133N.sound Hubs434F.sound Hubs024F.sound Joint.F3030.complete.read

end Seven.GateStar.Bank
