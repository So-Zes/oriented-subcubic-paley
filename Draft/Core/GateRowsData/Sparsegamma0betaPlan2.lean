module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsegamma0betaPlan2

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes770 : Array Nat := (wordBlock 8 60 0x4300430000000000000000000000000000000000430043000000000000000000c100c1000043004300000000000000000000000000000000c100c100 ++
      wordBlock 8 4 0x0).toArray
def d770 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 2 60 0x880000000088000044220000000044 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b770_0 : List Nat := wordBlock 22 15 0x3827bdc8b1c6f245ab9eb4aa95eea09cbe59c9f9201ae33813813c19fc4657abc8db6d6655c1c4ddc68
theorem h770_0 : d770.checked b770_0=true := by decide +kernel

def bad770 : List Nat := b770_0
theorem ok770 : d770.checked bad770=true :=
  h770_0

def codes772 : Array Nat := (wordBlock 8 60 0x650000006500000000000000000000000000000000c100c100c100c100 ++
      wordBlock 8 4 0x0).toArray
def d772 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0x202000000004444 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b772_0 : List Nat := wordBlock 22 9 0x37b0ffd7bdd726cca961daa1203d7fcddcdfa7b2cd2c8806bc
theorem h772_0 : d772.checked b772_0=true := by decide +kernel

def bad772 : List Nat := b772_0
theorem ok772 : d772.checked bad772=true :=
  h772_0

def codes778 : Array Nat := (wordBlock 8 60 0x8700000000000000870000000000c10dc100c1000000c10dc100c1000000c1000000c1870000c1000000c1870000 ++
      wordBlock 8 4 0x0).toArray
def d778 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x4000400b880b88080908090 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b778_0 : List Nat := wordBlock 22 42 0xd50f035430ad2200b487e6d21ef348776d05ddb416eacf2f8b0eb3bc3acb70eae7c3aa4f0c59bc3143f02fa7c0bbff0097bbc1d76f06b5ba5b7ee96a7ba594ee9629b89676db5c7b6d4466a9159aa35624757891c1a003b6800e45c38fe6fcce1b0c6e6a31a9a00d764e921651c15906814b47b
theorem h778_0 : d778.checked b778_0=true := by decide +kernel

def bad778 : List Nat := b778_0
theorem ok778 : d778.checked bad778=true :=
  h778_0

def codes796 : Array Nat := (wordBlock 8 60 0xa9000000000000000000000000000000a90000000000000000000000000000000000c1000000000000000000000000000000c1000000 ++
      wordBlock 8 4 0x0).toArray
def d796 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 4) (.low 4)]
  ⟨[.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,49,14],(wordBlock 2 60 0x800000008000000004000000040 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b796_0 : List Nat := wordBlock 22 6 0xe1248f61983c6e92aa20bca03f363f03b
theorem h796_0 : d796.checked b796_0=true := by decide +kernel

def bad796 : List Nat := b796_0
theorem ok796 : d796.checked bad796=true :=
  h796_0

def codes823 : Array Nat := (wordBlock 8 60 0xa10000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d823 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14],(wordBlock 1 60 0x100000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b823_0 : List Nat := wordBlock 15 1 0x4b6a
theorem h823_0 : d823.checked b823_0=true := by decide +kernel

def bad823 : List Nat := b823_0
theorem ok823 : d823.checked bad823=true :=
  h823_0

def codes824 : Array Nat := (wordBlock 8 60 0xc100c10000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d824 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 1 60 0x500000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b824_0 : List Nat := wordBlock 21 7 0x63a82a99f350b52a64d5d2201288cbb404b6a
theorem h824_0 : d824.checked b824_0=true := by decide +kernel

def bad824 : List Nat := b824_0
theorem ok824 : d824.checked bad824=true :=
  h824_0

def codes826 : Array Nat := (wordBlock 8 60 0xc1000000c10000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d826 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 1 60 0x44000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b826_0 : List Nat := wordBlock 20 1 0xe6246
theorem h826_0 : d826.checked b826_0=true := by decide +kernel

def bad826 : List Nat := b826_0
theorem ok826 : d826.checked bad826=true :=
  h826_0

def codes832 : Array Nat := (wordBlock 8 60 0xc100000000000000c10000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d832 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 1 60 0x80800000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b832_0 : List Nat := wordBlock 22 3 0x3543c0c3166ef075d
theorem h832_0 : d832.checked b832_0=true := by decide +kernel

def bad832 : List Nat := b832_0
theorem ok832 : d832.checked bad832=true :=
  h832_0

def codes848 : Array Nat := (wordBlock 8 60 0xc100c10000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d848 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 1 60 0xa0000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b848_0 : List Nat := wordBlock 22 3 0x30211ea280d62af85
theorem h848_0 : d848.checked b848_0=true := by decide +kernel

def bad848 : List Nat := b848_0
theorem ok848 : d848.checked bad848=true :=
  h848_0

end Seven.GateBits.Sparsegamma0betaPlan2
