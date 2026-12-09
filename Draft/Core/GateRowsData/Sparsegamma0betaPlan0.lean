module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsegamma0betaPlan0

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes124 : Array Nat := (wordBlock 7 60 0xca00000ca00000ca00000ca000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d124 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 1 60 0x88880000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b124_0 : List Nat := wordBlock 22 6 0xdebe3b7a65ed65b6b58f32c595cb160da
theorem h124_0 : d124.checked b124_0=true := by decide +kernel

def bad124 : List Nat := b124_0
theorem ok124 : d124.checked bad124=true :=
  h124_0

def codes130 : Array Nat := (wordBlock 8 60 0x870000008700000087000000870000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d130 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 1 60 0x111100000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b130_0 : List Nat := wordBlock 17 6 0x3da4bcd0bc66baaefcabc62af5
theorem h130_0 : d130.checked b130_0=true := by decide +kernel

def bad130 : List Nat := b130_0
theorem ok130 : d130.checked bad130=true :=
  h130_0

def codes284 : Array Nat := (wordBlock 8 60 0x430043000000000000000000000000000000000000000000c100c10000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d284 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 2 60 0x220000000000110000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b284_0 : List Nat := wordBlock 21 6 0x39691fc0375bfd15da725a06956e855c
theorem h284_0 : d284.checked b284_0=true := by decide +kernel

def bad284 : List Nat := b284_0
theorem ok284 : d284.checked bad284=true :=
  h284_0

def codes286 : Array Nat := (wordBlock 8 60 0x6500000065c1650065c16500650065c1650065c165000000000000000000c1000000c1000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d286 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0x202626226260000101000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b286_0 : List Nat := wordBlock 22 42 0xde92e758122c6157a922809ca816511428bb80210ae57c1e09817ca605de54695951a34916325458b95052364142b904e62412a38fe7313f9394fe2993f8134f5a453d6604f56713d56b4e41b63904a8bc87d2f20a4a2906289ae892ec91c844c720cd1678d451769144e543fb3e0e5f8439349
theorem h286_0 : d286.checked b286_0=true := by decide +kernel

def bad286 : List Nat := b286_0
theorem ok286 : d286.checked bad286=true :=
  h286_0

def codes292 : Array Nat := (wordBlock 8 60 0xc100008700000000c100008700000000000000870000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x870000).toArray
def d292 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x81008100010000000000000000000 ++
      wordBlock 2 4 0x10).toArray.map (fun i => commands[i]!)⟩

def b292_0 : List Nat := wordBlock 22 9 0x25c5b8876169f48ed61638d85793518d6d461b74795411e374
theorem h292_0 : d292.checked b292_0=true := by decide +kernel

def bad292 : List Nat := b292_0
theorem ok292 : d292.checked bad292=true :=
  h292_0

def codes310 : Array Nat := (wordBlock 8 60 0xa90000c1000000000000a90000000000a90000c1000000000000000000000000c100c100000000000000000000000000c100c1000000000000 ++
      wordBlock 8 4 0xa90000).toArray
def d310 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 4) (.low 4)]
  ⟨[.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,49,14],(wordBlock 2 60 0x20400200204000001100000011000 ++
      wordBlock 2 4 0x20).toArray.map (fun i => commands[i]!)⟩

def b310_0 : List Nat := wordBlock 22 15 0x2a2185a045623f09c724985a388d6222a9688cc50027d2353323070c899c013dbd4456790c46382c181
theorem h310_0 : d310.checked b310_0=true := by decide +kernel

def bad310 : List Nat := b310_0
theorem ok310 : d310.checked bad310=true :=
  h310_0

def codes340 : Array Nat := (wordBlock 7 60 0x650000065000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d340 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 1 60 0x11000000000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b340_0 : List Nat := wordBlock 20 3 0x92efe59e533fbaf
theorem h340_0 : d340.checked b340_0=true := by decide +kernel

def bad340 : List Nat := b340_0
theorem ok340 : d340.checked bad340=true :=
  h340_0

def codes346 : Array Nat := (wordBlock 8 60 0x87000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x870000).toArray
def d346 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 1 60 0x40000000000000 ++
      wordBlock 1 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b346_0 : List Nat := wordBlock 21 3 0x61638e8c36f1e550
theorem h346_0 : d346.checked b346_0=true := by decide +kernel

def bad346 : List Nat := b346_0
theorem ok346 : d346.checked bad346=true :=
  h346_0

def codes356 : Array Nat := (wordBlock 6 60 0x25025000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 6 4 0x0).toArray
def d356 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 1 60 0x5000000000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b356_0 : List Nat := wordBlock 21 3 0x655e7ebeb7cee19f
theorem h356_0 : d356.checked b356_0=true := by decide +kernel

def bad356 : List Nat := b356_0
theorem ok356 : d356.checked bad356=true :=
  h356_0

end Seven.GateBits.Sparsegamma0betaPlan0
