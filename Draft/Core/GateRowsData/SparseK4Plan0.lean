module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.SparseK4Plan0

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes368 : Array Nat := (wordBlock 8 60 0x3030303000000000000000000000000a2a2a2a200000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d368 : Chart :=
  let commands : Array Action := #[.empty, .different .zero (.low 3), .directed (.low 0) .zero]
  ⟨[.run,.run,.mark,.mark,.mark,.mark],[7,49,14,14,14,14],(wordBlock 2 60 0xaa0000005500000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b368_0 : List Nat := wordBlock 24 12 0xbe5277bdb1af968ba8954a187e6d677a68a86133fa5f51a24dc677416c212f6083270ba2
theorem h368_0 : d368.checked b368_0=true := by decide +kernel

def bad368 : List Nat := b368_0
theorem ok368 : d368.checked bad368=true :=
  h368_0

def codes374 : Array Nat := (wordBlock 8 60 0x212100002121000000000000000000008787212187872121212100002121000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d374 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 0), .directed (.high 2) (.low 2)]
  ⟨[.run,.mark,.run,.mark,.mark,.mark],[7,14,49,14,14,14],(wordBlock 2 60 0x50500000a5a5505000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b374_0 : List Nat := wordBlock 24 18 0xc7a8bfc7a87fbb6054a98340a9831b9f544e8a11776b2b0a6b2ab964de9f4c39e22e54b00fc1b60f34d40ec8df089b1a05570802d3e7
theorem h374_0 : d374.checked b374_0=true := by decide +kernel

def bad374 : List Nat := b374_0
theorem ok374 : d374.checked bad374=true :=
  h374_0

def codes394 : Array Nat := (wordBlock 6 60 0x940940000000940940000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 6 4 0x0).toArray
def d394 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1)]
  ⟨[.mark,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 1 60 0xa0a000000000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b394_0 : List Nat := wordBlock 24 6 0xbb0a9bbb053fad055dacfaa58fd9728fc95e
theorem h394_0 : d394.checked b394_0=true := by decide +kernel

def bad394 : List Nat := b394_0
theorem ok394 : d394.checked bad394=true :=
  h394_0

def codes446 : Array Nat := (wordBlock 7 60 0x42872644284000000000000000004287264428400000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d446 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 0), .different (.low 0) (.low 2)]
  ⟨[.run,.mark,.mark,.mark,.run,.mark],[7,14,14,14,49,14],(wordBlock 2 60 0x5a5000005a500000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b446_0 : List Nat := wordBlock 24 12 0xc8fe29c71d3cb06ecbaa1376a85ed4959b087ee2a56c3b626acfa45ff3e4472da024237f
theorem h446_0 : d446.checked b446_0=true := by decide +kernel

def bad446 : List Nat := b446_0
theorem ok446 : d446.checked bad446=true :=
  h446_0

def codes472 : Array Nat := (wordBlock 7 60 0x690000000000006900000000000069000000000000690000000 ++
      wordBlock 7 4 0x0).toArray
def d472 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3)]
  ⟨[.mark,.mark,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x10101010 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b472_0 : List Nat := wordBlock 22 6 0x815dba0521247dd211f49a2b431cac60f
theorem h472_0 : d472.checked b472_0=true := by decide +kernel

def bad472 : List Nat := b472_0
theorem ok472 : d472.checked bad472=true :=
  h472_0

def codes610 : Array Nat := (wordBlock 7 60 0x8402100000000000000004a0128086021800000000000000000000008402100000000000000004a012808602180 ++
      wordBlock 7 4 0x0).toArray
def d610 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed (.low 1) (.high 1), .different .zero (.low 1)]
  ⟨[.mark,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 2 60 0xcc00008844000000cc00008844 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b610_0 : List Nat := wordBlock 24 12 0xbbbca2bb5525ad6338ac7ff4a4bdce9e9c1990aedc8fef1a8bd1078192947f6408730dd5
theorem h610_0 : d610.checked b610_0=true := by decide +kernel

def bad610 : List Nat := b610_0
theorem ok610 : d610.checked bad610=true :=
  h610_0

def codes616 : Array Nat := (wordBlock 7 60 0x23800002380000238000023800197280019728000000000000000000238000023800002380000238001972800197280 ++
      wordBlock 7 4 0x0).toArray
def d616 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed (.low 2) (.high 2)]
  ⟨[.mark,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x808080814140000080808081414 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b616_0 : List Nat := wordBlock 24 18 0x877c1685d6f083cabb81bc4881547c760b4875b2a274ad3373a61272f77b70ea0370b5916da13f6c9a336bc913614f405d0ea44d60b0
theorem h616_0 : d616.checked b616_0=true := by decide +kernel

def bad616 : List Nat := b616_0
theorem ok616 : d616.checked bad616=true :=
  h616_0

def codes688 : Array Nat := (wordBlock 8 60 0xa9640000000000000000000000000000a9640000000000000000000000000000a9640000000000000000000000000000a96400 ++
      wordBlock 8 4 0x0).toArray
def d688 : Chart :=
  let commands : Array Action := #[.empty, .different (.low 1) (.low 3), .directed (.high 4) (.low 4)]
  ⟨[.mark,.mark,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x24000000240000002400000024 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b688_0 : List Nat := wordBlock 24 12 0x82f4a882f2088166b9758e8a758d3a72f7516edc0e6ed6ce6bc030606fe858bf6e495eab
theorem h688_0 : d688.checked b688_0=true := by decide +kernel

def bad688 : List Nat := b688_0
theorem ok688 : d688.checked bad688=true :=
  h688_0

end Seven.GateBits.SparseK4Plan0
