module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan3

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes210 : Array Nat := (wordBlock 8 60 0x87000d000d000d0087000d000d008700870087000d008700870087000d000d0087000d000d000d0087000d000d008700870087000d008700870087 ++
      wordBlock 8 4 0xd000d).toArray
def d210 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .empty, .directed (.high 5) .zero]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x466646644464446646664664446444 ++
      wordBlock 2 4 0x66).toArray.map (fun i => commands[i]!)⟩

def b210_0 : List Nat := wordBlock 23 60 0x59d1bea82d113bce4a6e18a4dbdb689058d111f4a21bdf43ac4a833fe503fe3206a2540c3d47fe354f880a9ef5dc3d9d22769848ea70b1a0cd03104a65d784cba85795038729e18a53ada4960581242f6247b344858b08feee90e05d20e7e63ff4587e52e8f85a61ee2aa396ce072c450e22f21a73ca2cb570591830af7c415a9182854904386d0844061061c4203cc83e11206f41e0d4bbe161d8c04048807e3700d05801995c0252a804928 ++
      wordBlock 23 40 0xaa412d547e86947b0d1f599a0255d3e483a6f8d1cd6e559ab2cd34770267f5f4cfd9899ed0733cf565b08ecaddcf95998d2b237a45dd54587ef8b0d9310d30e15ba54273ab826ad4f7cf25ef99b3c69a7771316ed1971d4425b636b46c133ad7f169ae0cbb510c9688a18bff76575406aea007
theorem h210_0 : d210.checked b210_0=true := by decide +kernel

def b210_1 : List Nat := wordBlock 23 26 0x3235b5e46051c880cf9042032071a640d3fc81649876b970287ddf4a5fbe4b3f7c7d5ef4e055cc974b9386b71ccfee328adc632bb8bdeb715baed8925d9c22fb36b3f662186c5782d7fe77
theorem h210_1 : d210.checked b210_1=true := by decide +kernel

def bad210 : List Nat := (b210_0 ++ b210_1)
theorem ok210 : d210.checked bad210=true :=
  (PointBits.Chart.checked_append _ h210_0 h210_1)

def codes220 : Array Nat := (wordBlock 8 60 0xa900a900a900a9000d00000000000000a900a900a900a9000d00000000000000a900a900a900a9000d00000000000000a900a900a900a9000d ++
      wordBlock 8 4 0x0).toArray
def d220 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x566664555666645556666455566664 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b220_0 : List Nat := wordBlock 22 48 0xe4c0cf92c51e28e138a1b6e04bcf78858de19136fba9d9c32346b23cd73d32f1e7ba162ee4d45b932cae365bb8d7e6cd5b4b3554a71c849c6f026e3b99ad4166b4d49a430e69030881109efefe7bfa71df08275f6fd85cb3617209768f55d334974bdd5cf00573bd0527aed08b1c3dfdfcf7f4e3c7a24debdf256e0486b121f855c7e093
theorem h220_0 : d220.checked b220_0=true := by decide +kernel

def bad220 : List Nat := b220_0
theorem ok220 : d220.checked bad220=true :=
  h220_0

def codes226 : Array Nat := (wordBlock 8 60 0xa9000000000000000000a90000000000a9000000000000000000a90000000000a9000000000000000000a90000000000a9000000000000000000a9 ++
      wordBlock 8 4 0x0).toArray
def d226 : Chart :=
  let commands : Array Action := #[.directed (.high 4) (.low 4), .empty]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0xbfefbfefbfefbfe ++
      wordBlock 1 4 0xf).toArray.map (fun i => commands[i]!)⟩

def b226_0 : List Nat := wordBlock 23 9 0x51e8028804d8ed932d6f2d8a5a55c3cec4a630f78896698a66c7
theorem h226_0 : d226.checked b226_0=true := by decide +kernel

def bad226 : List Nat := b226_0
theorem ok226 : d226.checked bad226=true :=
  h226_0

def codes228 : Array Nat := (wordBlock 8 60 0xd000d008b00a9000d00a9c10d00a9000d000d008b00a9000d00a9c10d00a9000d000d008b00a9000d00a9c10d00a9000d000d008b00a9000d00a9 ++
      wordBlock 8 4 0xc10d00a9).toArray
def d228 : Chart :=
  let commands : Array Action := #[.directed (.high 4) (.low 4), .empty, .directed (.high 5) .zero, .directed (.low 4) (.high 4), .directed .zero (.high 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 3 60 0x28a2c828888828a2c828888828a2c828888828a2c8288 ++
      wordBlock 3 4 0x888).toArray.map (fun i => commands[i]!)⟩

def b228_0 : List Nat := wordBlock 23 60 0x697d9ed2f769a5c70349c5b68d83ecec9b99d12d33a229673fbacd62a598e08b3149a66280ecc4dd1979efb0f9235fe5d6b979814dfe828351e4d2d0487fd690f6f7a1d5f44373be86e5310c0cca08f633e52b27ca318f85be9f0b4c349b2e6729ecba85794b84e291d8a4bbce89776c12dc0f25221c4862dc7edb30fdb041f4e4a3e9a4870c668dff581aab843556446a6228ce50515f18020d2d841a4287f9c20ff19a1ba89c32d81054619 ++
      wordBlock 23 40 0xb9355b725b66e4ac159c22fb382756626e2cc430d9879db2b5a75db71abb209d4e9d89acf2134e2f669a5c4d33619a65ff34c82a56bbf4ad6eb95506f2a9626552ac4a8c149421ad27fa3e2c459bdd2ac6caeded93cedb24d3b648506c7da6d8dfbdb1949b62a4a6c4f38d8095daf9adb5e7d8
theorem h228_0 : d228.checked b228_0=true := by decide +kernel

def b228_1 : List Nat := wordBlock 24 20 0xb972c8aa0baba25ccd646773644c9a644b436449ec64492864473e5f45f85f45c75f2e3c5f2dda5f2a375ef1f15e17685dfb6e5cd5e55c9d8c5c9ade
theorem h228_1 : d228.checked b228_1=true := by decide +kernel

def bad228 : List Nat := (b228_0 ++ b228_1)
theorem ok228 : d228.checked bad228=true :=
  (PointBits.Chart.checked_append _ h228_0 h228_1)

def codes260 : Array Nat := (wordBlock 8 60 0xe1000000e1000000e1000000e1000000e1000000e1000000e1000000e1000000 ++
      wordBlock 8 4 0x0).toArray
def d260 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x88888888 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b260_0 : List Nat := wordBlock 24 6 0xc22ab1bb1b0bba895dad0122a930daa3a87d
theorem h260_0 : d260.checked b260_0=true := by decide +kernel

def bad260 : List Nat := b260_0
theorem ok260 : d260.checked bad260=true :=
  h260_0

def codes266 : Array Nat := (wordBlock 8 60 0x65006500470047004700470065006500650065004700470047004700e1000000e1000000e1000000e1000000e1000000e1000000e1000000e1000000 ++
      wordBlock 8 4 0x65006500).toArray
def d266 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 2) (.high 2), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0xcc8888cccc88884040404040404040 ++
      wordBlock 2 4 0xcc).toArray.map (fun i => commands[i]!)⟩

def b266_0 : List Nat := wordBlock 24 21 0xc78655c750b7c53dc2c488dcc14689bef8f7bebc26be63b3b34cc9b2aeacb229d3adb3d19d8cd19c19279a35c896c51a8e61877dafd16523c764d71a64b8d1
theorem h266_0 : d266.checked b266_0=true := by decide +kernel

def bad266 : List Nat := b266_0
theorem ok266 : d266.checked bad266=true :=
  h266_0

def codes268 : Array Nat := (wordBlock 8 60 0xe100000000000000e100000000000000e100000000000000e100000000000000 ++
      wordBlock 8 4 0x0).toArray
def d268 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x80808080 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b268_0 : List Nat := wordBlock 24 3 0xc6e3c5c09afcb0e519
theorem h268_0 : d268.checked b268_0=true := by decide +kernel

def bad268 : List Nat := b268_0
theorem ok268 : d268.checked bad268=true :=
  h268_0

def codes278 : Array Nat := (wordBlock 8 60 0x6500000065000000650000006500000065000000650000006500e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100 ++
      wordBlock 8 4 0x6500).toArray
def d278 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x80808080808084444444444444444 ++
      wordBlock 2 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b278_0 : List Nat := wordBlock 24 60 0xa8a92ba351b6a146ca9677359676f596292b95715d9358669315578f33768ede338e2cda8dc7ae8dc7898bbbfe87bf3187b28186abe584b351849ead818ad980a6a37f9ca17f660f7d951b7d94ca7d58d779b75278b0b678479d76a37e762626738faa72954272467d718421713fe16f32a96c1ed56bb22d6b8be56b8b216b7c956af6996a82376a3c8b6a35a76a341f6a11ab697b9b68eb7568983a688fce688cbe68427a681cf66797bd673d4a660fbe65f5a5 ++
      wordBlock 24 12 0xc779abc7744fc74999beb5a2beaaeabe2ffaba60d5b958b1b34fd5b33a65b3253babbc3b
theorem h278_0 : d278.checked b278_0=true := by decide +kernel

def bad278 : List Nat := b278_0
theorem ok278 : d278.checked bad278=true :=
  h278_0

def codes283 : Array Nat := (wordBlock 8 60 0xc100c1000000000000000000000000000000c10000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xd00000000000d0d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d283 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x440000000400000000000000 ++
      wordBlock 2 60 0x800a0000000000000000000000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b283_0 : List Nat := wordBlock 24 18 0xe1f9d1d9c4e6d4b7b9c95b09c4ef67bad5d4a86fe1a01860982731981dc98fba2b87bb2687b4267f87cb7f7f516275055026834934ac
theorem h283_0 : d283.checked b283_0=true := by decide +kernel

def bad283 : List Nat := b283_0
theorem ok283 : d283.checked bad283=true :=
  h283_0

end Seven.GateBits.Sparsebeta1betaPlan3
