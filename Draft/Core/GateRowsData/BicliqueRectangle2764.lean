module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs142FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2764

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs000F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x8a0e14861225b438, 0x5054860225b438, 0x4513660225b438, 0x81e74c00bb951238,
   0x4d4e5a60b9423e, 0x5c0752ed31b438, 0x85d14c2714426a3c, 0x8561f4839471b438,
   0x841131371a84483e, 0x49c9e0bd31c238, 0x81d42288dd49ac38, 0x6368e6bd0a203c]

def area0 : Nat := 0x2ffb0ba45efa2142800504085

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a8710c471c238, 0x63b1371a84483e, 0x6aa760bd31c238, 0x88160244f441ae03,
   0x860449b2ec71ae03, 0x880446faa0e9ae03, 0x4a1514f441ae03, 0x5b94f2eb5df803,
   0x914ec2e2eb5df803, 0x9d9ba5d448e1ae03, 0x45ce62e35df803, 0x8c4de309aa7a3005]

def area1 : Nat := 0x848cc02c00000000110fffff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x938b8176e9be8405, 0x8c2205d8c8e1ae03, 0x4d710a88e1ae03, 0x800c23d89cd55003,
   0x800d6616ecd5f803, 0x81cca6a89cd55003, 0x9390e2e2e35df803, 0x8e88aa9a9380de05,
   0x8ed07528e0e1ae03, 0x8395011613891238, 0x430e5154426a3c, 0x83838762ed31b438]

def area2 : Nat := 0xb05120101001a3cf4c040800

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5c8da551be8405, 0x4df55899c55003, 0x4725daa35df803, 0x5aeae60225c238,
   0x830e21761225c238, 0x8e55c508b284483e, 0x830e41772c426a3c, 0x85d12c2714426a3c,
   0x83236c2714426a3c, 0x800ba6aa7b59f803, 0x84082e6a92a51238, 0x90048bc2e35df803]

def area3 : Nat := 0x10021eee00fe5d38a2e00005

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x81c9c76a9471b438, 0x838e05011c3e6a3c]

def area4 : Nat := 0x100a001000000110800200000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F2764

namespace Seven.GateStar.Bank

theorem r045000142 : AllLabels ⟨0,4,5⟩ ⟨0,0,0⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs045N.fits Hubs000F.fits Hubs142F.fits Hubs045N.sound Hubs000F.sound Hubs142F.sound Joint.F2764.complete.read

end Seven.GateStar.Bank
