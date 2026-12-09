module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan1

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes347 : Array Nat := (wordBlock 8 60 0x430043000000000000000000000000000000000000000000e100e10000000000e100e1000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x43004300).toArray
def d347 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0x8800000000004400440000000000 ++
      wordBlock 2 4 0x88).toArray.map (fun i => commands[i]!)⟩

def b347_0 : List Nat := wordBlock 24 6 0x853ab9a3dab67c92ff74c35682cbcfa00323
theorem h347_0 : d347.checked b347_0=true := by decide +kernel

def bad347 : List Nat := b347_0
theorem ok347 : d347.checked bad347=true :=
  h347_0

def codes349 : Array Nat := (wordBlock 7 60 0x328000032800003280000000000000000000000000000000000000000000000000000000000194000019400001940000194000 ++
      wordBlock 7 4 0x3280).toArray
def d349 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x222000000004444 ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b349_0 : List Nat := wordBlock 24 6 0x4bef6458512f5e6ca87d5b268e30b396286d
theorem h349_0 : d349.checked b349_0=true := by decide +kernel

def bad349 : List Nat := b349_0
theorem ok349 : d349.checked bad349=true :=
  h349_0

def codes353 : Array Nat := (wordBlock 7 32 0x86021800000000000000000000000094025000000000000000000000).toArray
def d353 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark],[2,49,14,14,14],(wordBlock 2 32 0x8800000011000000).toArray.map (fun i => commands[i]!)⟩

def b353_0 : List Nat := wordBlock 18 6 0x4f5a867de327df61bcb8b0ea343
theorem h353_0 : d353.checked b353_0=true := by decide +kernel

def bad353 : List Nat := b353_0
theorem ok353 : d353.checked bad353=true :=
  h353_0

def codes356 : Array Nat := (wordBlock 7 60 0x860218000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x8602180).toArray
def d356 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 1 60 0xa00000000000 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b356_0 : List Nat := wordBlock 22 6 0x848fee1244f94f9ee53ec1b5cdd2d739e
theorem h356_0 : d356.checked b356_0=true := by decide +kernel

def bad356 : List Nat := b356_0
theorem ok356 : d356.checked bad356=true :=
  h356_0

def codes359 : Array Nat := (wordBlock 8 60 0x43004300430043004300430043004300430043004300430043004300e100e100e100e100e100e100e100e10000000000000000000000000000000000 ++
      wordBlock 8 4 0x43004300).toArray
def d359 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x888888888888884444444400000000 ++
      wordBlock 2 4 0x88).toArray.map (fun i => commands[i]!)⟩

def b359_0 : List Nat := wordBlock 24 21 0x835bd3853c3ba39815a22a84a4e3f27c13207b45918be6ff806ca173dac074b4ca74976f74e1f982cedf83224582492182de359f08039fa4179f214ca00520
theorem h359_0 : d359.checked b359_0=true := by decide +kernel

def bad359 : List Nat := b359_0
theorem ok359 : d359.checked bad359=true :=
  h359_0

def codes361 : Array Nat := (wordBlock 8 60 0xa1000000000000000000000000a10000 ++
      wordBlock 8 4 0x0).toArray
def d361 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14],(wordBlock 1 60 0x8004 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b361_0 : List Nat := wordBlock 21 4 0x20d383a0925f877d06475
theorem h361_0 : d361.checked b361_0=true := by decide +kernel

def bad361 : List Nat := b361_0
theorem ok361 : d361.checked bad361=true :=
  h361_0

def codes362 : Array Nat := (wordBlock 8 60 0x43004300000000000000000000000000000000000000000025002500c100c10000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x43004300).toArray
def d362 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.high 1), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 2 60 0xcc0000000000884400000000000000 ++
      wordBlock 2 4 0xcc).toArray.map (fun i => commands[i]!)⟩

def b362_0 : List Nat := wordBlock 22 12 0xb7f20e23612bbdfd2f7894bcead676805a0440e85153a0be0647803938cce4acc6
theorem h362_0 : d362.checked b362_0=true := by decide +kernel

def bad362 : List Nat := b362_0
theorem ok362 : d362.checked bad362=true :=
  h362_0

def codes363 : Array Nat := (wordBlock 8 60 0xa1000000000000000000000000000000000000000000000000000000a1000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d363 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14],(wordBlock 1 60 0x80000008000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b363_0 : List Nat := wordBlock 21 4 0x75242bec81a0bc8ec54b3
theorem h363_0 : d363.checked b363_0=true := by decide +kernel

def bad363 : List Nat := b363_0
theorem ok363 : d363.checked bad363=true :=
  h363_0

def codes364 : Array Nat := (wordBlock 8 60 0xc10000000000c10000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xd0000000000000000000000000000000000c100 ++
      wordBlock 8 8 0xd0d00000000).toArray
def d364 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x400400000000000 ++
      wordBlock 2 60 0x8000000004 ++
      wordBlock 2 8 0xa00).toArray.map (fun i => commands[i]!)⟩

def b364_0 : List Nat := wordBlock 24 18 0x1ee3e7307088395c9191bd60a3751dac2b43776f79776fcd7784ce77855a778f7577901db8fc82c13cc3c914eed1bda7d97e9de1b3a9
theorem h364_0 : d364.checked b364_0=true := by decide +kernel

def bad364 : List Nat := b364_0
theorem ok364 : d364.checked bad364=true :=
  h364_0

end Seven.GateBits.Sparsealpha1betaRevPlan1
