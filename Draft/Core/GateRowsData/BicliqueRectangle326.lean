module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs240FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F326

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs134F.chart Hubs240F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x100bc4647c, 0x1021f1905a, 0x101275905a, 0x119232740a,
   0x12318e740a, 0x11939e2c14, 0x1064390eb5, 0x1008692a5a,
   0x132c196a7c, 0x132045905a, 0x1013c4647c, 0x1009f1905a]

def area0 : Nat := 0x208000269fca0429a0e532000a6829a0a0029a00050000000194a823f18d842db5fd4f3fbfc63f73caded9548cf0108002

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x11d51d48e7, 0x13a3fe9046, 0x118a9e028c, 0x11cb9e7494,
   0x1209ae9046, 0x11ea32740a, 0x127216740a, 0x146c190eb5,
   0x10d459ba5a, 0x1063c4647c, 0x116a74b87c, 0x11935a028c]

def area1 : Nat := 0x7df1e72f41dc67f9dff5f79f4e776db9e797dfd1040003f7f1a6bef7a99e9a3a36ea296da7ef7a08eaff88647ff6110082

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x20132399f20a, 0x1aa115f20a, 0x18ca0d2814, 0x17b37418b8,
   0x1114392a5a, 0x100ce8647c, 0x19ec816a7c, 0x102275905a,
   0x101458c8f1, 0x1191f1905a, 0x11ac067494, 0x102c38b8b8]

def area2 : Nat := 0x23110ab0a686d528a0ac600408380000ee709012d702406f5ffd7b1bfdedf6f7fdff6f6ff971f39cccef3ddd34b96a4401

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x120275905a, 0x1323c4647c, 0x120539ecf1, 0x1404352a5a,
   0x11933a5021, 0x16420d2814, 0x132115f20a, 0x197a31f20a,
   0x16712a02b5, 0x108d2decf1, 0x14a232740a, 0x13b3b9f20a]

def area3 : Nat := 0xad890064a78c302af03c62a582b203388200fd000028280008a47ab2a2af3dfc33e3d9a6bf8e3830d1868036abba0a72db

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x18c0ca740a, 0x14aa16740a, 0x2004a98a740a, 0x17ea325021,
   0x14d951f20a, 0x13939df20a, 0x17b0899c7c, 0x151b9df20a,
   0x1193662c14, 0x13216d3a21, 0x167118c821, 0x141b9c6414]

def area4 : Nat := 0xadebb37edfc90cbcfcd7fb5fab7a35fed7dadffd6ff5bc0000000001000400008440010860001000000000040000860000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x20022a306a0a, 0x10135a028c, 0x1323c67eb8, 0x137ce8647c,
   0x1583390646, 0x15211a5021]

def area5 : Nat := 0x10c4010e43e053995a35210c7107ad7801019400009084010249080206d090629b1000230000004108402bb800006d392f

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F326

namespace Seven.GateStar.Bank

theorem r001134240 : AllLabels ⟨0,0,1⟩ ⟨1,3,4⟩ ⟨2,4,0⟩ :=
  Masks.labels Hubs001N.fits Hubs134F.fits Hubs240F.fits Hubs001N.sound Hubs134F.sound Hubs240F.sound Joint.F326.complete.read

end Seven.GateStar.Bank
