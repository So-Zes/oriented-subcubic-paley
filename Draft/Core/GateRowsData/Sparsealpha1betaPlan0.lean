module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan0

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes125 : Array Nat := (wordBlock 7 60 0x4b0d2c34b0d2c3010c043010c0430000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d125 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed (.low 1) (.high 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x9999111100000000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b125_0 : List Nat := wordBlock 24 12 0xab98e98836097db2dd0e26390e1b810dd1f30bd7ec0bc27c0b395408154e073b52071072
theorem h125_0 : d125.checked b125_0=true := by decide +kernel

def bad125 : List Nat := b125_0
theorem ok125 : d125.checked bad125=true :=
  h125_0

def codes131 : Array Nat := (wordBlock 7 60 0x10c0430000000010c043010c0430000000010c043000000000000000000000000000000000000094025000000000940250000000 ++
      wordBlock 7 4 0x0).toArray
def d131 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0x220022220022000000000011001100 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b131_0 : List Nat := wordBlock 23 12 0x8b09e8abe820b098a0e52a118e07631ab7c60af80a5d9814a5c01f084832433063852
theorem h131_0 : d131.checked b131_0=true := by decide +kernel

def bad131 : List Nat := b131_0
theorem ok131 : d131.checked bad131=true :=
  h131_0

def codes151 : Array Nat := (wordBlock 7 60 0x238000000000000000000238000023800000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x2380).toArray
def d151 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.mark,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x200220000000000 ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b151_0 : List Nat := wordBlock 23 6 0x34c01e697df0cf34239e63af30dd06619b6
theorem h151_0 : d151.checked b151_0=true := by decide +kernel

def bad151 : List Nat := b151_0
theorem ok151 : d151.checked bad151=true :=
  h151_0

def codes157 : Array Nat := (wordBlock 7 60 0x1a4000000000001a4000000000001a4000000000001a4000 ++
      wordBlock 7 4 0x0).toArray
def d157 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x4040404 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b157_0 : List Nat := wordBlock 23 6 0x2eb3695d66a8ac604358c04e3eab9c7d557
theorem h157_0 : d157.checked b157_0=true := by decide +kernel

def bad157 : List Nat := b157_0
theorem ok157 : d157.checked bad157=true :=
  h157_0

def codes202 : Array Nat := (wordBlock 8 60 0xcbcb00000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0xcbcb).toArray
def d202 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 5) (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 1 60 0x30000000 ++
      wordBlock 1 4 0x3).toArray.map (fun i => commands[i]!)⟩

def b202_0 : List Nat := wordBlock 22 6 0x9850f61f4017f8f8ce37022f6f6882c2d
theorem h202_0 : d202.checked b202_0=true := by decide +kernel

def bad202 : List Nat := b202_0
theorem ok202 : d202.checked bad202=true :=
  h202_0

def codes341 : Array Nat := (wordBlock 8 60 0x4300430043004300000000000000000043004300430043000000000000000000000000000000000000000000000000e100e100e100e100 ++
      wordBlock 8 4 0x0).toArray
def d341 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x2222000022220000000000004444 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b341_0 : List Nat := wordBlock 24 9 0x9f1fec82da9f74dffd403bf9403ba52774a727747d1bef681bef22
theorem h341_0 : d341.checked b341_0=true := by decide +kernel

def bad341 : List Nat := b341_0
theorem ok341 : d341.checked bad341=true :=
  h341_0

def codes347 : Array Nat := (wordBlock 8 60 0x4300430000000000430043000000000000000000000000000000000000000000e100e10000000000e100e1 ++
      wordBlock 8 4 0x0).toArray
def d347 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0x555555556655665555555555445544 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b347_0 : List Nat := wordBlock 23 6 0x304c15ce4c167020da32dbb0575b1866e3f
theorem h347_0 : d347.checked b347_0=true := by decide +kernel

def bad347 : List Nat := b347_0
theorem ok347 : d347.checked bad347=true :=
  h347_0

def codes349 : Array Nat := (wordBlock 8 60 0xe1000000e1000000e100000000000000000000000000000000000000000000000000000000000000000000e1000000e1000000e1000000e10000 ++
      wordBlock 8 4 0xe100).toArray
def d349 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x222000000004444 ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b349_0 : List Nat := wordBlock 24 6 0x81d6ba73b2bf6cb62e55c94444096f3ed08d
theorem h349_0 : d349.checked b349_0=true := by decide +kernel

def bad349 : List Nat := b349_0
theorem ok349 : d349.checked bad349=true :=
  h349_0

def codes359 : Array Nat := (wordBlock 8 60 0x43004300430043004300430043004300e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e1 ++
      wordBlock 8 4 0x0).toArray
def d359 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x555555666666664444444444444444 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b359_0 : List Nat := wordBlock 23 21 0x623785c2c62b3f5cae7bbea40ba80721d40e13e5d45d419c97811c7a7438908067ff58cf05517b1762f16945cec48b83b90e79ee1c860c34ed906802a
theorem h359_0 : d359.checked b359_0=true := by decide +kernel

def bad359 : List Nat := b359_0
theorem ok359 : d359.checked bad359=true :=
  h359_0

end Seven.GateBits.Sparsealpha1betaPlan0
