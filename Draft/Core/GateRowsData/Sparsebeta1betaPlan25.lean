module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan25

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes416 : Array Nat := (wordBlock 8 60 0x4700000047000000000000000000000047000000470000000000000000a10ba10ba10ba10b0000000000000000a10ba10ba10ba10b ++
      wordBlock 8 4 0x0).toArray
def d416 : Chart :=
  let commands : Array Action := #[.directed (.high 4) .zero, .directed .zero (.high 4), .empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0xaaababaaaaababaaaa4444aaaa4444 ++
      wordBlock 2 4 0xaa).toArray.map (fun i => commands[i]!)⟩

def b416_0 : List Nat := wordBlock 24 60 0x51cb784393074392eb428c6b428c4f3e08aa3e089c3af4d63af4c838c73c38c7043809343809263586e33586c7311aea311adc3019f72f16122f16042c023e2c02302acee32acec727bd1827bcfc25bb2b24a73b24a71f233c70233c381f60e31f60d51f60c71f609d1d5d861d5d6a1c2f791c2f4f1b225c1b2224181660160150160118119f8f119f730fba000fb9e40fb9d60fb9c80eb8240eb8160cf39c0cf38e0b743e0b74220b74140b7406075d93075d69 ++
      wordBlock 24 40 0x8d46818d46578d463b8801238800dd86fa8786fa4184fd0484fcb0824b75824b677b8c417b8c337b8c257b8bfb795853795845785ad7785aad770b9e770b7476447f7644717211ff7211b970fec270fe986ef18a6ef1606dcb336dcaed6ab7356ab70b69b5c069b56c679fab679f6553d8e853d8b051cbb0
theorem h416_0 : d416.checked b416_0=true := by decide +kernel

def b416_1 : List Nat := wordBlock 24 23 0xc3f663c3f61dbeda46beda1cb8818fb88181b4671fb46711ad610dad60ffa7a816a7a7eca59adea59ab49fbeab9fbe659eb80f9eb7c9928de4928dba928d9e928d908d468f
theorem h416_1 : d416.checked b416_1=true := by decide +kernel

def bad416 : List Nat := (b416_0 ++ b416_1)
theorem ok416 : d416.checked bad416=true :=
  (PointBits.Chart.checked_append _ h416_0 h416_1)

end Seven.GateBits.Sparsebeta1betaPlan25
