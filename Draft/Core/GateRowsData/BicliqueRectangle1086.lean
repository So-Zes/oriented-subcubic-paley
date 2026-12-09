module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs120FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1086

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs134F.chart Hubs120F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x127559f4ab, 0x104296ace4, 0x1083023a39, 0x1103f95672,
   0x1014752c39, 0x108558f239, 0x106b917239, 0x10c475e472,
   0xd5a3aab, 0xd58e439, 0x1062ad0039, 0xc75c872]

def area0 : Nat := 0xf6fffdfff7fff77fffdfffff35ff731fbff77fff7dfffdffffefffdfff7fff77fffffffff35ff7bbfbff77ffffffffdffffef5fdbefbdff77ffdbfffff35ff6bbfbff77fcb78fff5ffff6fffdfffffff77fffdfffffb5ff739fbff77fff7dfffdffff6f5fdb2f3ffe73faf9ff7ff25ff631fbef77febff3ff1ffff6fffdf3f7ffe73fbfdfd7ff25ff731fbef77fff7d7ffdffff6f7fdf2fbffe73faf9fd7ffa5ff639fbef77feb7d3ff1fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x100a599e72, 0x12005dc839, 0xb24f239, 0x1023e90039,
   0x1018b97239, 0x104d592c39, 0x1042ad0039, 0xb915639,
   0x12605dc839, 0x10111e5872, 0x100a39f4e4, 0x100aae5872]

def area1 : Nat := 0xc83f29aa8af8e69acf2f5d3fe29bebfd0c792d72db802e29eca7729aaaa78e79acf2fdd3de29bebfd0c7d2d72db000629e8a7b29a88afce71acc6fc938a29bcbfdce612d62da000a29eca7729aa8a7ce69acf6f5d3de29bebfdcf7d2d76db000629e8a7729aaaa78e71a442f9d34e29bebfd05152d76db000629eca7329a8aa78e68a4d2f0c3ba29bcbfd8e642532db802229eca7f29aa8afce69acd6f5d3fa29bebfd4f712d72db802e29e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1893f95672, 0x14e296ace4, 0x102505c839, 0x1953023a39,
   0x1013917272, 0x1009ca4839, 0x102c74f239, 0x1013ae8272,
   0x1103924839, 0x101aade472, 0x1123210039, 0x100a397239]

def area2 : Nat := 0x9edbedafb7fcd6be9da40d3f3ebb535ec63bbd5248d7fc5bec6d32d6c4359d7defc9f793f319fc537cff92d42f5c4b5af66cd1adeec35dd7fef9ff7a3f399fffb78ff5bd56fdc4b5af6dedb69edb7dcd6defdef7d3f309f5bdfcffdbd5659d7fddfe9edbedaff7fdd7be9dbf5d3f3fbbd77ec63bbd52fdd7fc7fededbf9eff79dd6fefdfd3d7b3cbf5f5bcffffd5659d7f9dfe56d949ed379cd6c6f98c2c12309e535b8de0001040d7f9dfe

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x198be9c839, 0x139999c839, 0x1062599e72, 0x1063e90039,
   0x100b74e439, 0x106b268272, 0x1089a17239, 0x1012ccf239,
   0x1024b10039, 0x1024b9e472, 0x101374e439, 0x104a0a4839]

def area3 : Nat := 0x8e7b29e92af5a79aef4bfd3b66bbc63f4a5dbde492842229edb5e29abaaf4f27bc54f5d306a9bc1340405bd6492d26629ed25f89692afcf6f3cf4fed296cbbc338c22d3de492d2660960a52a9a92e7ce23ecdd355186ebbf475c627dd4000008229a5a5729e826f4d7dbcf4dfd3966bbd37f4e5dbdc000d26629a0b5329e822f0879acf0cfd3966bbc23f4e7cbdc000000229a8e7ba9e92efde6baef4bfd3b6ebbd67dc62dbde492842229e

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1093317272, 0x101171c8ab, 0x100bae8272, 0x100b210039,
   0x1022397239, 0x8b17239, 0x89e8272, 0x100b763a72,
   0x1020b15639, 0x10153dc8ab, 0x10c8217272, 0x101491c8ab]

def area4 : Nat := 0x55924bb062314b86081c293fa5bb41050c5800a0ca16e00006192028c0378cf22908c8a3e902ce33d8e500028cac0b400055d75bbd6f31ce97d80c697fb4bfc73c160d5ce0ca56f400055d55b316e114917d80c487e84b247351e555c60ca44b400075924bb56f39cfb6989ceb3fb5bfe33d8c5908a8ca16f000014934bb463218e86d91c293fb5bfc73c000908e0ca56f400051924ba42330cf82180c293fb4bfc33d0c5800a0ca12e0000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1086

namespace Seven.GateStar.Bank

theorem r005134120 : AllLabels ⟨0,0,5⟩ ⟨1,3,4⟩ ⟨1,2,0⟩ :=
  Masks.labels Hubs005N.fits Hubs134F.fits Hubs120F.fits Hubs005N.sound Hubs134F.sound Hubs120F.sound Joint.F1086.complete.read

end Seven.GateStar.Bank
