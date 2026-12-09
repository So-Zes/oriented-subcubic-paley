module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan218

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3243 : Array Nat := (wordBlock 8 60 0x61a3610761a3610700000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0x0 ++
      wordBlock 8 8 0x0).toArray
def d3243 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) .zero, .directed .zero (.low 3), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0xb9b900000000000000000000 ++
      wordBlock 2 60 0x0 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b3243_0 : List Nat := wordBlock 24 60 0x3babb53b98693b8c463b15a53b02593af6363a7f953a6c493a602639e98539d63939ca1639534838bd3838272837911837719b36fb083664f835cee83538d834a2c8340cb83376a832e098324a8831b478310b3c30ff2e30691e2fd30e2f3cfe2ea6ee2e10de2d7ace2ce4be2c4eae2bb89e2b228e2a8c7e29f66e29605e212b3d20a1a0201eab200b901f75801edf701e49601db3501d1d401c87301bf1201b5b101ac5001a2ef01998e01902d010e10c0898e9 ++
      wordBlock 24 40 0x8a4ee486c24180cf5e7f2bb572b2626b268e69fa7c62d26358455f5274ba4188554175094168e640f24540def940d2d6405c354048e9403cc63fc6253fb2d93fa6b63f30153f1cc93f10a63e9a053e86b93e7a963e03f53df0a93de4863d6de53d5a993d4e763cd7d53cc4893cb8663c41c53c2e793c2256
theorem h3243_0 : d3243.checked b3243_0=true := by decide +kernel

def b3243_1 : List Nat := wordBlock 24 60 0xcc6d7bcbd76bcb415bcaab4bca153bc97f2bc8e91bc8690cc8530bc7bcfbc726ebc690dbc5facbc564bbc27629b9c198ac2fc7ab99b7ab03a7aa6d97a9d787a94177a8ab67a81557a77f47a6e937a65327a5bd17a52707a490f7a41998a38388a2ed78a25768a1c158a12b48a095389fff289f69189ed3089e3cf89da6e89d10d89c7ac898ee2f95e9a293a787931177927b6791e557914f4790b9379023278f8d178ef7078e60f78dcae78d34d78c9ec78c08b7 ++
      wordBlock 24 32 0xe5c0bee52aaee4949ee3fe8ee3687ee2d26ee23c5ee1a64ee1103ee07a2edfe41edfc573df4e0edeb7fede21eedd8358dced48dc5738dbc128db2b18da9508d9fef8d97137d968e8d8d2d8d83cc8d7a6b8d710a8d67a98d5e488d42ab5cd038b
theorem h3243_1 : d3243.checked b3243_1=true := by decide +kernel

def bad3243 : List Nat := (b3243_0 ++ b3243_1)
theorem ok3243 : d3243.checked bad3243=true :=
  (PointBits.Chart.checked_append _ h3243_0 h3243_1)

end Seven.GateBits.Sparsebeta1betaPlan218
