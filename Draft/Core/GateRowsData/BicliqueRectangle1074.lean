module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs110FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1074

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs110F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1391b1e841, 0xcb86041, 0x1391e9e841, 0x159bd10459,
   0x1828a1987a, 0x10120a9c08, 0x11212d5610, 0x1014569c08,
   0x10226e1a10, 0x1321aaac20, 0x1023321a10, 0x156b523a08]

def area0 : Nat := 0xcec7bf3f7cf693ce4f1d31e47ff3f7cc180ce4f9c30002bb28090000ea30000f292a088cb0000a823b2cf2900008cb00000001411d044000e90459014434110000000000051079440000003591f4449c0e906d905447fd1000000000005107d44000a9d1010ea30490fbd2e188cb1a50a823ffcfbd3e708cb0000c415dd5d15438ce9077df1643451df341808c33fdffd74000fefffbbfefffdfeefeb9bfe6fffffeff209feeeeb95d47bbe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1171c96608, 0x1009058620, 0x12119a5c10, 0x1012129c08,
   0x10c9ea5c10, 0x11cb160a20, 0x115bd20a20, 0x1190cd6608,
   0x1129656608, 0x1392ce0a59, 0x1193924a7a, 0x16f2ad0410]

def area1 : Nat := 0xedb50acd2b7de569b2f69bda50acffb7fed0002f69baa400059c5e7135c04d0ada74d1eda40001343b69fde400059c4000efbdfeeffbfdeffbbaf6bfda7feeffbffef8283fe9baa7fcbde9bfefffafd2fd69efae7fa7fef0000000fe9bdeb4c27fa6cbcbde97da6debffaf7fafda7fe91343a48ffebdeb4c24000fffffffffffff6fdbffffffa77effffffedfffe728fffffa6af29bca79079cb6b0ab4a2525ac200039cb00000000003fcb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1320e5e8bb, 0x11d2ad9820, 0x11026e1a10, 0x11cd59fa59,
   0x1012f08208, 0x14b8a1987a, 0x1212c06041, 0x14b0c10459,
   0x104aacb208, 0x132208b208, 0x106295987a, 0x10c3190459]

def area2 : Nat := 0xff77f9dda77f9cef77f9de737f9cfe739c5fe77fdd0003f9dff77f9f52559cc7b1ffdfe73d686ff7b9cfff77fdd0003f9dff77f9d525679ced37f9de7350009e73fddfe77fdd0003f9dfff7fbdffd4df4e997ffdf7f7ff5bfd79c5fe77ffd5fd3f9dbdf3fbdedf7ffdeff7fed96b3ffdfff7fe10003fe50003f9c00000000000000000000000000000000000000000000000001a117bfbef0df45b1bbe6fffdff7efdb78f4b12eab5fd0000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x13619a7c10, 0x115ab61a10, 0x1424756608, 0x112aae4a20,
   0x14abd10459, 0x10cb321a10, 0x131cd85082, 0xb913659,
   0x11aa6c6041, 0x11928e4a7a, 0x12637a0ab3, 0x13519a7c10]

def area3 : Nat := 0xeb4da8b75c3d8fdfdf7decb49e87df7bff3ffc0420eb41b8efd35e873e2ec01fd34f49bf2df8f0003fcd0001e87ff3c000ff37fb73b1fdefd49ffdfff7ffb7ff37d270003fcfba0fffefbcd67175c3493ffcf6514b41e715343ff3ffc7671eb43e63ed37fb20423d23fdbafdabf667ba0003fef0000000ff37fb2bfb92603bd39cd0003fcff77c000ff3649a0003ffd820bfef

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1273160a20, 0x1390e5467a, 0x1194754682, 0x119559fa41,
   0x11c8cd7608, 0x12019a7c10, 0x119b164a20, 0x1184767c10,
   0x1211455610, 0xc14d4b3, 0x101320d441, 0x1323d29c08]

def area4 : Nat := 0xaef3ff9d6f3ffdfff7ffddf77ffdff77ffdfef3fbc9c73ff9ff4fffb3dc7ff3ffef6db5f4fffb934fff3ffcee13fe4fffbafe2bbaffec520fffbffaffefbee9ee3b69fefbfbe6da6bb80283ff3bfabff1ffde7bb7fcffff9247ff18299de60003ff1ffedff37de6763ffefffbffeffeadb4fffbffcfff3ffec000ada3ffbfdf7fffffffffffffffffff7ffff0002fef6da7ffbada00007da40006fa2b682da5be80003b6900000006da4000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x10499a9c08, 0x11a414b208, 0x1424748208, 0x100c75e820,
   0x119414b208, 0x1192ccf410, 0x11930cf410, 0x1021ca8c08,
   0x100bd23a08, 0x13910d5608]

def area5 : Nat := 0xffb9ff2f6fdff6efafff7ffe9fb7ffdffe2ef38c92ff78000eb28c92f6fdff6efadff7ffe9db77fc7fe0eb28c92ff78000ed23598d6e7fe1eda7ff9ffa75b97fc7fe9ed27fd8eb20000ffebdbaf6fbdfeffabbdeffe9db696cbdeaef2bfdaff780008208c827618d028208102ba29d8600000008208c82fe38000fff1f6054c5ff6ff8fff73d81731ffddfe2ed30000c9700000000000000000000000000000000000000000000000000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 1372 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F1074

namespace Seven.GateStar.Bank

theorem r005110234 : AllLabels ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs005N.fits Hubs110F.fits Hubs234F.fits Hubs005N.sound Hubs110F.sound Hubs234F.sound Joint.F1074.complete.read

end Seven.GateStar.Bank
