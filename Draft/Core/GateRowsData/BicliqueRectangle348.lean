module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs234FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F348

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1061ca8c08, 0x1540a0f441, 0x100b90c27a, 0x1320553659,
   0x11ca8dd808, 0x1191268c08, 0x128c152408, 0x119415d808,
   0x1192d5d820, 0x14ec192410, 0x1324c89208, 0x126c749210]

def area0 : Nat := 0x2b4233ae66dacce94fbdbbbff37bef7cadc4b468cb12c0000f9cb63edeffedefbdfa5ff3ff7fffb7dcf7d98e84a12c0000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x120c752408, 0x13d5592641, 0x118bf68c49, 0x14e9c92659,
   0x11caad0410, 0x100b0e7c10, 0x132c15d808, 0x1064369c08,
   0x100d3a4a20, 0x1191856608, 0x100c357608, 0x1359e9e841]

def area1 : Nat := 0x1ed28a8c4348cef3cf4712193cbbd7bc8f650c40000000bbc71ce69ac8632dca18d6d8800621a4952a7a10c17dce18c000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x124c986041, 0x11d29cc420, 0x1493d45082, 0x1192746210,
   0x11dc598808, 0x1644157649, 0x14e9aa4a59, 0x1524748208,
   0x100455d808, 0x137965ea10, 0x124bd24c08, 0x1184767c10]

def area2 : Nat := 0xd1cb6bf9d67cdff4adadefdae6fb6139cf65467adf9ce800025c200a243214da49cde725a2927000092025c012825a6010

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x119439d810, 0x118c74e493, 0x141d592641, 0x1190c59892,
   0x1193110449, 0x10324a5c49, 0x9aa8c49, 0x1004d92408,
   0x100455d810, 0x12ab9a8c49, 0x1171ea0a59, 0x1315590449]

def area3 : Nat := 0x7bc271bc437b6f74bd473fdfb109ddbfd7f77fe10ab4fb7f70ee2969c434b64241c004a5a69094d949690ef694b0000290

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x11a905d808, 0x1194749210, 0x120d599820, 0x1324156649,
   0x11dbb07292, 0x1324752408, 0x1001e98859, 0x1642add810,
   0x1190c52408, 0x11922a0ab3, 0x1192ce0a92, 0x166231d810]

def area4 : Nat := 0x36f6bda8ff58c6b49fe57fdeeb5ff95df77b6de9dfbffc08034d291acd379cfb4bce55fda6b5f301fd7f34d294fbcff4fb

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x100558c410, 0x14aa4c9220, 0x1001052620, 0x1229ca7c59,
   0x119559fa59]

def area5 : Nat := 0x7cdae1384398437481e53fdae4005145d617cffe7374bce303fd0e9000080000080e93082000004000003fece100000fb4

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F348

namespace Seven.GateStar.Bank

theorem r001140234 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs001N.fits Hubs140F.fits Hubs234F.fits Hubs001N.sound Hubs140F.sound Hubs234F.sound Joint.F348.complete.read

end Seven.GateStar.Bank
