module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan208

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3189 : Array Nat := (wordBlock 8 60 0xa381098100000000a3a32b09000000000000000000a300090000000000000000000000000000000000000000000000000000000000810081 ++
      wordBlock 8 60 0xa3810981 ++
      wordBlock 8 8 0x8100000000).toArray
def d3189 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 4), .empty, .directed (.low 4) .zero, .directed (.low 1) (.low 5), .directed (.low 5) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 3 60 0x2496102496e22492492ca249249249249249249249208 ++
      wordBlock 3 60 0x249249249249249249249249249249249249249249610 ++
      wordBlock 3 8 0x248249).toArray.map (fun i => commands[i]!)⟩

def b3189_0 : List Nat := wordBlock 23 60 0xa4395d4844ca8a44ecfa695933b711b9401cb93d39726b72e49ade43fdb3c06b678036beec6c3fbf1761292ec24c5cae38a3293d41dd2a83a1d5067faa0c9d5308cba60e454c197a981a753028aa101e541a7ea834ead005c39fa7403f4e767c6f8cc448618884830ffb861fc60bb92e1771982ed2585da1a0ba47a16bd9c2102b041a980835050fa1d21cf8da39e88473ac48e72791bff9437c4546f7648dea311bce4221037441ab0883536 ++
      wordBlock 23 40 0xf045adcb3a3b966e572c55ee58935ca988b8dbef71b71ae35d5dc6b7ab834b96ffe42d58db5aabf8b4f3ac69e2cbd3c287a76c8f4eccde9830cd1ef699ed5af3d9f1e7adc3cf58778aa42f13d8de124c5c132db61930ec2c1f5855f2b0a2b561392abe67357ca9aaf8c055f0bcaba5e3d6cb27
theorem h3189_0 : d3189.checked b3189_0=true := by decide +kernel

def b3189_1 : List Nat := wordBlock 24 60 0xcd0358cb6150cb2efbcb2b27ca184bca1477c430b1c42e65c28ea9c28c5dc1fea7bc8690bc82bcbb6d5ab9cdd8b9ca04b451beb4116eb3c70db39175b2b20db246ddaa7d00aa5b37aa5763aa11d0a94487a940b3a3f4d8a3ed30a3e806a3a7b6a1c778a1bfd09bda2a9bb3279baf539b4ed298fa6f98f69b9308479303af92f3a492be0c927cef9278578b5c8d8a34dc8a304489ba8589a98489a4ec8292398289e682879a817b8980e7de80e59279c68f78b08a ++
      wordBlock 24 17 0xe5b5fbe59bfee59456e52aa3e36e9ee366f6dce418dcdf80dcd7bbdc58c0dc5428dbc10bd410add40c15d38555d380bdd2f60c
theorem h3189_1 : d3189.checked b3189_1=true := by decide +kernel

def bad3189 : List Nat := (b3189_0 ++ b3189_1)
theorem ok3189 : d3189.checked bad3189=true :=
  (PointBits.Chart.checked_append _ h3189_0 h3189_1)

end Seven.GateBits.Sparsebeta1betaPlan208
