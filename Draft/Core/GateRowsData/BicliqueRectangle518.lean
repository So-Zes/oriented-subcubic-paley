module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs142FSound
public import Draft.Core.GateRowsData.Hubs350FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F518

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs350F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x414d72ed08de16, 0x82008be32b9a3860, 0x8066ae2033561c60, 0x8080313650f55288,
   0x804093532b9a3860, 0x430ca9a9961860, 0x82110df14cd61860, 0x594d72e9ce2216,
   0x8d03cc92ed08de16, 0x5af2a8c554de16, 0x8d05cc68c554de16, 0x8046f3514b561c60]

def area0 : Nat := 0x75f400e2e0bef8b3fa05291

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x476aa652221c60, 0x4df541b37d7c88, 0x416d72ed08de16, 0x98c40c92ed08de16,
   0x48aaa652221c60, 0x4d552033561c60, 0x8228a6fa5b561c60, 0x5b85037c4e94a6,
   0x84204d78714d7c88, 0x4ec9e123561860, 0x443186ba84a027, 0x41e5044bf1ae2c]

def area1 : Nat := 0x1d5006e2007e28257017467e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x43c6f6d284a027, 0x89c04ae72c6e6816, 0x4fa89aa8ee2216, 0x8d474748c554de16,
   0x820caaa9ab980860, 0x57d1a9ab980860, 0x570ac898f40288, 0x4025044bf1ae2c,
   0x4046f6d284a027, 0x4eb5489b7d7c88, 0x8042e3b1239a1c60, 0x47caa9aa221c60]

def area2 : Nat := 0x278012eecadee3440c3596880

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x55489730d26816, 0x85c452aaa8ee2216, 0x4751864d50de16, 0x80a8c76123561860,
   0x6329e731961860, 0x94008c6aa9ce2216, 0x85d9d152ed08de16, 0x804caaa9ab980860,
   0x445186ba84a027, 0x4235037bf1ae2c, 0x418a828508de16, 0x41119344d0a027]

def area3 : Nat := 0x1bfdb95df56fc009000148380

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x441541a269ae2c]

def area4 : Nat := 0xf000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F518

namespace Seven.GateStar.Bank

theorem r001350142 : AllLabels ⟨0,0,1⟩ ⟨3,5,0⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs001N.fits Hubs350F.fits Hubs142F.fits Hubs001N.sound Hubs350F.sound Hubs142F.sound Joint.F518.complete.read

end Seven.GateStar.Bank
