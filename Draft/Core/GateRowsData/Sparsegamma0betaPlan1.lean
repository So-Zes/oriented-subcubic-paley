module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsegamma0betaPlan1

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes363 : Array Nat := (wordBlock 8 60 0xa100000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d363 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14],(wordBlock 1 60 0x80000000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b363_0 : List Nat := wordBlock 20 1 0xc54b3
theorem h363_0 : d363.checked b363_0=true := by decide +kernel

def bad363 : List Nat := b363_0
theorem ok363 : d363.checked bad363=true :=
  h363_0

def codes364 : Array Nat := (wordBlock 8 60 0xc1000000000000000000000000000000000000000000c10000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xd000000000000c10d000d0000000000000000c10d000d000000000000000000000000000d00000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d364 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x1000000000010000000000000 ++
      wordBlock 2 60 0x200062000062000000200000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b364_0 : List Nat := wordBlock 24 30 0xa50ed69d7b728e54b1777a367764ac7759e76ec6ed65f3be605c5f5d1a0154479b512a474b71254968d84299d839311432b42d3065612ba00a28c8eb24e87322336f1ecdfb195cf916bf981299f2111c9a0f9fc70ba81f0a9e95
theorem h364_0 : d364.checked b364_0=true := by decide +kernel

def bad364 : List Nat := b364_0
theorem ok364 : d364.checked bad364=true :=
  h364_0

def codes366 : Array Nat := (wordBlock 7 60 0x10c04300000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d366 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 1 60 0x500000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b366_0 : List Nat := wordBlock 21 3 0x6c0feaa68dadaa67
theorem h366_0 : d366.checked b366_0=true := by decide +kernel

def bad366 : List Nat := b366_0
theorem ok366 : d366.checked bad366=true :=
  h366_0

def codes372 : Array Nat := (wordBlock 8 60 0xc1000000c1000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d372 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 1 60 0x2200000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b372_0 : List Nat := wordBlock 21 1 0x1cb917
theorem h372_0 : d372.checked b372_0=true := by decide +kernel

def bad372 : List Nat := b372_0
theorem ok372 : d372.checked bad372=true :=
  h372_0

def codes382 : Array Nat := (wordBlock 7 60 0x1a4000000000001a4000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d382 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 1 60 0x404000000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b382_0 : List Nat := wordBlock 21 3 0x6047668a6e325e9c
theorem h382_0 : d382.checked b382_0=true := by decide +kernel

def bad382 : List Nat := b382_0
theorem ok382 : d382.checked bad382=true :=
  h382_0

def codes390 : Array Nat := (wordBlock 8 60 0xc100000000000000c10000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d390 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 1 60 0x80800000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b390_0 : List Nat := wordBlock 22 7 0x2b1a37ac65ceb18afac5faeb1727ac598eb159f
theorem h390_0 : d390.checked b390_0=true := by decide +kernel

def bad390 : List Nat := b390_0
theorem ok390 : d390.checked bad390=true :=
  h390_0

def codes416 : Array Nat := (wordBlock 7 32 0x10c0430000000010c04300000000000000000000000000000000000).toArray
def d416 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark],[2,49,14,49,14],(wordBlock 1 32 0x50500000).toArray.map (fun i => commands[i]!)⟩

def b416_0 : List Nat := wordBlock 19 3 0x12a23d70959fd48
theorem h416_0 : d416.checked b416_0=true := by decide +kernel

def bad416 : List Nat := b416_0
theorem ok416 : d416.checked bad416=true :=
  h416_0

def codes604 : Array Nat := (wordBlock 4 60 0xb0000000b000000000000000b000b000b0000000b000000000000000b00 ++
      wordBlock 4 4 0xb00).toArray
def d604 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 5) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 1 60 0x404000444040004 ++
      wordBlock 1 4 0x4).toArray.map (fun i => commands[i]!)⟩

def b604_0 : List Nat := wordBlock 21 18 0x396a33cafcbd98c06c85b363f05ada15d428269f43f329019871acc2fa63eba6c3f1961ce5aaa85553402a9569528a9
theorem h604_0 : d604.checked b604_0=true := by decide +kernel

def bad604 : List Nat := b604_0
theorem ok604 : d604.checked bad604=true :=
  h604_0

def codes658 : Array Nat := (wordBlock 7 32 0x1a4000000000001a4000000000001a4000000000001a4000).toArray
def d658 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.run],[2,14,14,49,49],(wordBlock 1 32 0x4040404).toArray.map (fun i => commands[i]!)⟩

def b658_0 : List Nat := wordBlock 19 3 0x17737e5d56449d3
theorem h658_0 : d658.checked b658_0=true := by decide +kernel

def bad658 : List Nat := b658_0
theorem ok658 : d658.checked bad658=true :=
  h658_0

end Seven.GateBits.Sparsegamma0betaPlan1
