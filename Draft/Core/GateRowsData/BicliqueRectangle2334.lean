module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs113FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2334

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs113F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x686fe6f295165e, 0x664f8419e06612, 0x646f66f2d8fe4c, 0x60cf067264cc1d,
   0x6872c8fba88617, 0xbc590a74f968320e, 0xcfe2ed462a985a17, 0xcea65155f22c8018,
   0x676e94f9a8d05f, 0x656b5449788009, 0xcfe4113531589224, 0xced8aa42a0fc682f]

def area0 : Nat := 0x1004403020800912044090ea0288002048906804820208001000c4030208d0700000021640c02060800000085120000595

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xced9aa5421744815, 0xcf62ea6331406a2b, 0xc9dce7c2f9508408, 0xcc9dee963ae10412,
   0xca224eb6c2790e5e, 0xcde2ed961254f82b, 0xcedfecd60a451624, 0xcc212c64fa34a249,
   0xd1d6c97228d05620, 0xce20cfe7a3306c1d, 0xb618c9a489fcbc54, 0xd2a18bd45a0c440c]

def area1 : Nat := 0x2228088000010800000020008000000000000001082420588120c00010040820440100100400014244831440000120c008

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x656c55a9608a09, 0x668ff7ba24a408, 0x645136b2d11616, 0x64efe609146c23,
   0xbf1e2a431948320e, 0xd32551778a7cb625, 0xd328f0c739985618, 0xcc1e08b4193c2c13,
   0xcca16b03613c6612, 0xb5d8cb5449782c09, 0xcc9fcd346998a012, 0xbf9cea5459a4842f]

def area2 : Nat := 0x1004000000000004a0180230000027001201024080500400000003ec0020000402c0000008121000210880080840008000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd0dfcd0461789a1b, 0xcde1c94419844a1f, 0xd15bc9e45900581f, 0xc05dccb64ad8cc1b,
   0xbf9ba8d3c1b46e1d, 0xd223e7e3b9a06626, 0xcde26ef5c1ecb836, 0xd0d94a5471144809,
   0xd0dd2a5369245a0d, 0x676cd5ba55225e, 0x66f1f6a3250c4a, 0x660de5e2789c2c]

def area3 : Nat := 0x41050006402000800012041041004002000240100020028c5000000020000242085000009084100000a140000002292

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x66f2074b0d3e51, 0x692f151a0c6019, 0x692f753a59062b, 0xd218ca136168561c,
   0xc19bc992e8742610, 0xd2a3eea6f29c8617, 0xd1a6f11449b8b42b, 0xc9e1cee420cc5008,
   0xd0d94bd210a8320c, 0xc25bcce36960581f, 0xcbe0cd85f9b4cc1d, 0xcb1faf16428ca619]

def area4 : Nat := 0x200308200800000000208a00300000000000002082008000220010480208100042004a000018a020814221210420000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xc09dec8448cc5a1d, 0xbdde2d84496c2008, 0xd0de0d763a1c9412, 0xd19fcc9509685607,
   0xd15d2a6330c85617, 0xc0990a6468cc4819, 0xcaa04ef5c1e0a435, 0xcd604ef3213c3e19]

def area5 : Nat := 0x4080001410000000000002484908208000200800000001000020000002000000000080000208000000000000080000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2334

namespace Seven.GateStar.Bank

theorem r034113112 : AllLabels ⟨0,3,4⟩ ⟨1,1,3⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs113F.fits Hubs112F.fits Hubs034N.sound Hubs113F.sound Hubs112F.sound true 1 Joint.F2334.selected Joint.F2334.complete

end Seven.GateStar.Bank
