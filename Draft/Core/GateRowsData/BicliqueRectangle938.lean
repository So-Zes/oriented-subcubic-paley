module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F938

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs044F.chart Hubs543F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd58e439, 0xb915639, 0xc75c872, 0xd5a3aab,
   0x15d9901001, 0xc747200, 0xaace400, 0xd59c800,
   0x1559c85e10, 0x1ab3906801, 0x19f2084817, 0x1a54944004]

def area0 : Nat := 0xbbefbdfffbffffefffffdfff9bffffff7ffafffdfffbfff7ffefffdfffbfff7ffefffdfff9fffbfff7ffefffdfffbfff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x192b304817, 0x1881c81002, 0x15d9a08203, 0x19f3250406,
   0x157208ba08, 0x16a184260b, 0x15d9045c16, 0x182acc921a,
   0x19317c9227, 0x19335c9201, 0x17aa48a002, 0x1559044003]

def area1 : Nat := 0xef3f7edf7fc1b032ee7ff431b8ef36f4092f9ed3e5673bfefa5bf13d894904089cb1bf17ce272afc87f8d5f410c258f05d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x17624cde04, 0x192b306805, 0x1ab3917606, 0x1882087408,
   0x17624d2413, 0x17aa486216, 0x149a486e16, 0x1933b0921f,
   0x3556a13c9003]

def area2 : Nat := 0x2408c40000e7939a4120433de411480e3808200040268e79b08a987608865b79f534c0001f7de988e704d3034ca08ada7

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 392 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F938

namespace Seven.GateStar.Bank

theorem r004044543 : AllLabels ⟨0,0,4⟩ ⟨0,4,4⟩ ⟨5,4,3⟩ :=
  Masks.labels Hubs004N.fits Hubs044F.fits Hubs543F.fits Hubs004N.sound Hubs044F.sound Hubs543F.sound Joint.F938.complete.read

end Seven.GateStar.Bank
