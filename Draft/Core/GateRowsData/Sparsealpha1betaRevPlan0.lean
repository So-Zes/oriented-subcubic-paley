module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan0

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes125 : Array Nat := (wordBlock 7 60 0x8602180860218086961a586961a500000000000000 ++
      wordBlock 7 4 0x0).toArray
def d125 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x888899990000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b125_0 : List Nat := wordBlock 24 12 0x15d820448910299dac74b24f72f01f74c14b82cf4c81582482e84a9eeb409f09469e282e
theorem h125_0 : d125.checked b125_0=true := by decide +kernel

def bad125 : List Nat := b125_0
theorem ok125 : d125.checked bad125=true :=
  h125_0

def codes131 : Array Nat := (wordBlock 7 60 0x4a0128000000004a01280000000000000000000000000000000000008602180000000086021808602180000000086021800000000 ++
      wordBlock 7 4 0x0).toArray
def d131 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed (.low 1) (.high 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0x880088000000000044004444004400 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b131_0 : List Nat := wordBlock 24 12 0x87c26d7d5639aaf75d732bd773ebaf73ec7381aa1082490a824a929ea1269f01749f03c0
theorem h131_0 : d131.checked b131_0=true := by decide +kernel

def bad131 : List Nat := b131_0
theorem ok131 : d131.checked bad131=true :=
  h131_0

def codes151 : Array Nat := (wordBlock 7 60 0x11c000011c00000000000000000011c000011c000 ++
      wordBlock 7 4 0x0).toArray
def d151 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x440044 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b151_0 : List Nat := wordBlock 22 6 0xd31c334c6fed023cf408bbdd28f374a20
theorem h151_0 : d151.checked b151_0=true := by decide +kernel

def bad151 : List Nat := b151_0
theorem ok151 : d151.checked bad151=true :=
  h151_0

def codes157 : Array Nat := (wordBlock 7 60 0x34800000000000348000000000003480000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x3480).toArray
def d157 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x20202000000000 ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b157_0 : List Nat := wordBlock 24 6 0x6f85dc6f870276ec7576ecd78536bb85377f
theorem h157_0 : d157.checked b157_0=true := by decide +kernel

def bad157 : List Nat := b157_0
theorem ok157 : d157.checked bad157=true :=
  h157_0

def codes201 : Array Nat := (wordBlock 8 32 0xa9000000000000000000000000000000a9000000).toArray
def d201 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 4) (.low 4)]
  ⟨[.tip,.mark,.mark,.mark,.run],[2,14,14,14,49],(wordBlock 1 32 0x80008).toArray.map (fun i => commands[i]!)⟩

def b201_0 : List Nat := wordBlock 18 3 0x33c46d92e3b56b
theorem h201_0 : d201.checked b201_0=true := by decide +kernel

def bad201 : List Nat := b201_0
theorem ok201 : d201.checked bad201=true :=
  h201_0

def codes202 : Array Nat := (wordBlock 8 60 0xcbcb000000000000000000000000000000000000000000000000000000000000cbcb0000 ++
      wordBlock 8 4 0x0).toArray
def d202 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 5) (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 1 60 0xc0000000c ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b202_0 : List Nat := wordBlock 22 6 0x5233418ad006af462d70c6bf2fd337b83
theorem h202_0 : d202.checked b202_0=true := by decide +kernel

def bad202 : List Nat := b202_0
theorem ok202 : d202.checked bad202=true :=
  h202_0

def codes339 : Array Nat := (wordBlock 8 32 0xa100a100000000000000000000000000).toArray
def d339 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.run,.mark,.mark,.mark],[2,49,14,14,14],(wordBlock 1 32 0xa000).toArray.map (fun i => commands[i]!)⟩

def b339_0 : List Nat := wordBlock 19 3 0xe56b98593c0351
theorem h339_0 : d339.checked b339_0=true := by decide +kernel

def bad339 : List Nat := b339_0
theorem ok339 : d339.checked bad339=true :=
  h339_0

def codes340 : Array Nat := (wordBlock 8 60 0x470000004700000000000000000000c1000000c10000000000000000000000c1000000c10000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d340 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0x202000004040000040400000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b340_0 : List Nat := wordBlock 22 12 0x44c3d13b4f55be9972dc84cb732b2b195d85ceb758ffdd654f7ef8de241cf890ff
theorem h340_0 : d340.checked b340_0=true := by decide +kernel

def bad340 : List Nat := b340_0
theorem ok340 : d340.checked bad340=true :=
  h340_0

def codes341 : Array Nat := (wordBlock 8 60 0x430043000000000000000000000000000000000000000000000000e100e100e100e1000000000000000000e100e100e100e1000000000000000000 ++
      wordBlock 8 4 0x430043).toArray
def d341 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x220000000000004444000044440000 ++
      wordBlock 2 4 0x22).toArray.map (fun i => commands[i]!)⟩

def b341_0 : List Nat := wordBlock 24 9 0x6a46e0b8cab0cf7ada62369a623bd8cac3b8cac6580d46a80d4b0
theorem h341_0 : d341.checked b341_0=true := by decide +kernel

def bad341 : List Nat := b341_0
theorem ok341 : d341.checked bad341=true :=
  h341_0

end Seven.GateBits.Sparsealpha1betaRevPlan0
