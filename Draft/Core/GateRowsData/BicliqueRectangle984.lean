module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs135FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F984

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs120F.chart Hubs135F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x16b940582a, 0x179325125d, 0x1a6391a6c1, 0x189a791440,
   0x1a11bc4e07, 0x192ba9125d, 0x161304c824, 0x1a1220e42c,
   0x315799204e17, 0x1a2b5c540f, 0x19ac762260, 0x186308e46d]

def area0 : Nat := 0x366478872240807eac98f1e7c5bf3e7cf8f3e11fbb3e7c79f36fdfbb7efcd9b1e7cd9f3e6c50b222c38b066dfbf767df9f1e7cf9f3e3cf9d7aedfbd1e7c58e3e6cf9f362c18b061c183166c5ad722c18054b440f3a0678f983c5021e2e5cb1e2c78b9d2e7cb962d5cf97365cb962e7cf9e3c58b5e0150b142c7ee9fbe7af9e3b780930c40b162e7a31e2a58ad53e7cf9f3e7cf9ebe78f162978b562d58b14ae7ef9ebe78e5f2e5c9932658b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19cc416288, 0x178288a027, 0x18d3f5922e, 0x1a31f48817,
   0x18a2850e60, 0x1a6359842c, 0x19ab713c80, 0x17e399a827,
   0x15197caa24, 0x19b4498689, 0x3137db114250, 0x1a641192a0]

def area1 : Nat := 0xb7ebfbbb7ed5dbbf2c59fbe7ec7efe6edddb92798b766e48301cbd93b6651cb3420d9c966e5eed42441d7e00e09260069f16e801b3725dcbc1ac489128e1f0d4021804620f0b127068cb17ae9b3672e5bb74cddbb62f0e347870e18302548c7a840993275e9d2a74e2078f1c1d72e402820c58992ac1a3d60d5c3012f5ebd22f5c995271ea50a458087a60ab8600180000050b0000080000046ad7af5e957af0c993874e193871e3c7af4cb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18ab09101e, 0x17237cba24, 0x19ac4d9e61, 0x17db5ca000,
   0x15aa851451, 0x19a4593c3e]

def area2 : Nat := 0x20020002140010e3c386060c0851a1c0870e0c3800e1c103001c1870e1c0020a0c0050e181860000082060438f0e1c38706143830a1c3800e0c38606000010200285000c004001400300080070408000000000000035e252af5a9d3ad5ebd6a44e985ab5e2c28754a850a50a14234aad72e589d0a712b572d4e9840b1620001542058b1c254a804b910a10011080428408000530b18a96850ebd7af5eb57ac000000000001a54a953a54e9

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,2,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F984

namespace Seven.GateStar.Bank

theorem r004120135 : AllLabels ⟨0,0,4⟩ ⟨1,2,0⟩ ⟨1,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs120F.fits Hubs135F.fits Hubs004N.sound Hubs120F.sound Hubs135F.sound true 1 Joint.F984.selected Joint.F984.complete

end Seven.GateStar.Bank
