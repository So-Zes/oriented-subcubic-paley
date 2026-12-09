module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan4

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes582 : Array Nat := (wordBlock 8 32 0xcb43cb43000000000000000000000000cb43cb43000000000000000000000000).toArray
def d582 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed (.high 4) (.low 4)]
  ⟨[.tip,.run,.mark,.mark,.run],[2,49,14,14,49],(wordBlock 2 32 0x9900000099000000).toArray.map (fun i => commands[i]!)⟩

def b582_0 : List Nat := wordBlock 20 12 0x249d847f661bc6fc8be2aa7239c8c1cdc95e0bb8912ede33f9b4889c4f25
theorem h582_0 : d582.checked b582_0=true := by decide +kernel

def bad582 : List Nat := b582_0
theorem ok582 : d582.checked bad582=true :=
  h582_0

def codes583 : Array Nat := (wordBlock 8 60 0x6565e10f0000e1000000e100000fe147000fe1470000e1000000e1006565e10f6565e10f0000e1000000e100000fe147000fe1470000e1000000e100 ++
      wordBlock 8 4 0x6565e10f).toArray
def d583 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 2) (.high 2), .directed (.low 5) .zero, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 3 60 0x90b0080080ca0ca00800890b90b0080080ca0ca008008 ++
      wordBlock 3 4 0x90b).toArray.map (fun i => commands[i]!)⟩

def b583_0 : List Nat := wordBlock 24 60 0x3bbab53c9c00451ecc46e1624c754b4c767150b75f543c845914aa5916945f645d5f66a9335d6d34643c3671d37054506d622c6d72406d78286f7fa272bd086ce1f0752094752dfa75399979488d78969674dfe27513ef7d715f7a43897a44af7fce3d80d4d980fa5d85b81285c01c85c31086c6cd841d508551ac8577f48bdaf28eeec68e42f6890ae0890cca8c710292de8494ebbc96329c8feb3a8fed869536c4a14a2eabb4a8b204c4b95b58c1b8bfc5fb97 ++
      wordBlock 24 12 0x854920c636a1080c111847718c23418c23320ed6922f4d529243a292436315eb3315eb1
theorem h583_0 : d583.checked b583_0=true := by decide +kernel

def bad583 : List Nat := b583_0
theorem ok583 : d583.checked bad583=true :=
  h583_0

def codes588 : Array Nat := (wordBlock 8 32 0xc1000000c10000000000000000000000c1000000c1000000).toArray
def d588 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.mark,.run,.mark,.run],[2,14,49,14,49],(wordBlock 1 32 0x880088).toArray.map (fun i => commands[i]!)⟩

def b588_0 : List Nat := wordBlock 20 3 0xba9f5c09d8d4e4a
theorem h588_0 : d588.checked b588_0=true := by decide +kernel

def bad588 : List Nat := b588_0
theorem ok588 : d588.checked bad588=true :=
  h588_0

def codes589 : Array Nat := (wordBlock 8 60 0xe100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000e100e100e1000000e100 ++
      wordBlock 8 4 0xe100e100).toArray
def d589 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x2a2a2a2a2a2a2a2 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b589_0 : List Nat := wordBlock 24 60 0x6e02f46e14926e15876e3b3a7120ed7247b3725c2c73859e73878873d19e73e4607841fc786c4c7a0ee77b7a927b7b877c82237c64a97c776b7c59f1809c937e0c0d8270c28271e882841682a99a87d0648863c7883512896eca896ff089a2da89db2089f33e89d5c48f97988c83c490388e9096589060c09093aa91e8c091eaaa94fe7e93749469036969634c6aa7bea48ea0aa8bfab27666b2775bb06ae7bab289bf8e7cbf8fa2be8968c65cddc65d70c5da53
theorem h589_0 : d589.checked b589_0=true := by decide +kernel

def bad589 : List Nat := b589_0
theorem ok589 : d589.checked bad589=true :=
  h589_0

def codes591 : Array Nat := (wordBlock 8 32 0xe100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100).toArray
def d591 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.run,.run,.mark,.run],[2,49,49,14,49],(wordBlock 1 32 0xaaaaaaaa).toArray.map (fun i => commands[i]!)⟩

def b591_0 : List Nat := wordBlock 22 15 0x24eb17af5af2bd780af629abd7e295a672569cd95ab0a56a91c06deed6d17c46ccf11b95c470a311bc6
theorem h591_0 : d591.checked b591_0=true := by decide +kernel

def bad591 : List Nat := b591_0
theorem ok591 : d591.checked bad591=true :=
  h591_0

def codes596 : Array Nat := (wordBlock 8 32 0xc143c14300000000c100c100c100c100c143c14300000000c100c100c100c100).toArray
def d596 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.run],[2,49,14,14,49],(wordBlock 2 32 0x6600444466004444).toArray.map (fun i => commands[i]!)⟩

def b596_0 : List Nat := wordBlock 20 12 0x249e047f761bc57c7af9c8b3ec8bd1a980caa5d4aa6fadef12e0aa2e0b97
theorem h596_0 : d596.checked b596_0=true := by decide +kernel

def bad596 : List Nat := b596_0
theorem ok596 : d596.checked bad596=true :=
  h596_0

def codes598 : Array Nat := (wordBlock 8 60 0xc1000000c1000000c100c10000000000c1000000000000000000c10000000000c1000000c1000000c100c10000000000c1000000000000000000 ++
      wordBlock 8 4 0xc1000000).toArray
def d598 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 1 60 0x222820082228200 ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b598_0 : List Nat := wordBlock 22 18 0x7dbf8e10bfa8deb4a393838fcfee54c229d4916768aaa025ca9349aa54ceaa142ab8f3e2e3d8bc1267304ac2d190ef46530
theorem h598_0 : d598.checked b598_0=true := by decide +kernel

def bad598 : List Nat := b598_0
theorem ok598 : d598.checked bad598=true :=
  h598_0

def codes599 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e143e14300430043e100e100e100e100e100e100e143e143e100e100e100e100e143e14300430043e100e100e100e100e100e100 ++
      wordBlock 8 4 0xe143e143).toArray
def d599 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 2 60 0x444466224444446644446622444444 ++
      wordBlock 2 4 0x66).toArray.map (fun i => commands[i]!)⟩

def b599_0 : List Nat := wordBlock 24 60 0x1cb6a21cb6a91cb8f57668a583ac9183ad249209199209ac9398f292c666a0b0abaec2beaf7f78680c1d77372a8742ef9461ec94d36da2bd51a2be77bf7661bf7787c09b9dbfe9086a89df87852ba47922a50ff6b2af6fb29a92b411bab411eb6ae1387b51cd7b52c289d3daa7f0eeb4c3edb4c4e2b60672b5a68dc3216bc403166e7ece7d48d28baf758bfadfc59105c516b6c6d8e6c6d9aa6f67617fce837ff4389c3b4e9c11949df9489df9aaaa6e7e712698 ++
      wordBlock 24 9 0x1ed5253d95f9412c8b412ca7412dcd16a2e328de0028de0e28dff8
theorem h599_0 : d599.checked b599_0=true := by decide +kernel

def bad599 : List Nat := b599_0
theorem ok599 : d599.checked bad599=true :=
  h599_0

def codes601 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e10000000000000000000000e1000000e100e100e100e100e100e100e100e100e10000000000000000000000e1000000e100 ++
      wordBlock 8 4 0xe100e100).toArray
def d601 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xaaa0022aaaa0022 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b601_0 : List Nat := wordBlock 24 27 0x714e7b729d73787cf076e5a37d56fb7d57f07d713580fa5d8828d285428d8e2bbb8e2ce18e42e18c71029613759614089632799536c4a15889a165e1abbd45abea86b8d33ab958799c199e9a36b69d8db8
theorem h601_0 : d601.checked b601_0=true := by decide +kernel

def bad601 : List Nat := b601_0
theorem ok601 : d601.checked bad601=true :=
  h601_0

end Seven.GateBits.Sparsealpha1betaRevPlan4
