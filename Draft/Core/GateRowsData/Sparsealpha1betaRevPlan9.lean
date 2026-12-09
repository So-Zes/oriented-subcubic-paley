module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan9

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes877 : Array Nat := (wordBlock 8 60 0xe1000000000000000000000000000000e10000008b000000e100000000000000000000008b000000e100000000000000000000 ++
      wordBlock 8 60 0xf0000008b000000a9000000000000000f008b00000000000fe10f0000000000a9008b00000000000fe10f0000000000a900000000 ++
      wordBlock 8 8 0x8b000000a9).toArray
def d877 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 4) (.high 4), .directed (.high 4) (.low 4), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x40000000000040080040000000080040000000 ++
      wordBlock 3 60 0x4002003000004080004300003080004300003000 ++
      wordBlock 3 8 0x2003).toArray.map (fun i => commands[i]!)⟩

def b877_0 : List Nat := wordBlock 26 60 0x2453bdcae8d062bb60a8aefdbc2bedf90b3ead42d0f41cb968e72e5b90cb9739f2e5e3ecb97e572e60eccb9638b2b715e0f97f0d46a16e91fc8ab5385b35598cb85d96fe4d057cf3519598d66eab366845cd9a1db3668a7cd99ecb36a3424da8d0e36a3444da8d1336f496cdbd3e336f58bcdbd1973729c70dca71f3729c88dca725380e2c0e03afc380ef00e03728382c30ce0b0c4382c320e0b0c9a45232e914b17a452f6e914743aa6899aa9a32aaa68fbaa9a01aba6d84ae9b79aba6e79ae9b54e ++
      wordBlock 26 30 0xbb1c0c4d237b174ea905d400017515705d4ab817540505d5570174d5205eafd717bebec5f208d17e40e461b9c51874128577b8122b781893dfa725014e4949b81255654c9a591326979bc9a63cb269a49c9a6e83269cf7c9a53b7274dc5c9d99af
theorem h877_0 : d877.checked b877_0=true := by decide +kernel

def bad877 : List Nat := b877_0
theorem ok877 : d877.checked bad877=true :=
  h877_0

def codes879 : Array Nat := (wordBlock 8 60 0xf000f00430043000f000f000f000f000f000f000f000f000f000f0000000000000000000000000000000000e100e100e100e100e100e100e100e1 ++
      wordBlock 8 4 0x430043).toArray
def d879 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.low 5) .zero, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.run,.mark,.mark],[2,49,14,49,14,14],(wordBlock 2 60 0x667766666666665555555544444444 ++
      wordBlock 2 4 0x77).toArray.map (fun i => commands[i]!)⟩

def b879_0 : List Nat := wordBlock 23 60 0x884ae14c274ac9ac95935c47dfc902a3c6eb10086d4720dbe541afaf03608286c1080d99081bd49c3761187a0990f41da1cdb44c1900a53d3968f2170b49d6899d88884a712a9b266f13540c6836755889a3c1134794547650a8ecf1536c62a82fc5482b8a973b167e382ceb2c602980c05bc16bf806ef8ad50d59aa1ab98da79354c12c63ad48c75af18f8b632472c63b398c8ca71997bc338d2471d168e3ad51ac346009f9c027e3809a24 ++
      wordBlock 23 12 0x231e407fd36173b8e3c181eb31dc80a9d7018dd012a17f43d97afb8c366c4d7dbe733
theorem h879_0 : d879.checked b879_0=true := by decide +kernel

def bad879 : List Nat := b879_0
theorem ok879 : d879.checked bad879=true :=
  h879_0

def codes883 : Array Nat := (wordBlock 7 60 0x6500000650000065000006500000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d883 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x111100000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b883_0 : List Nat := wordBlock 22 6 0x70709dc1ceb9d0ca674575c37c730e0a4
theorem h883_0 : d883.checked b883_0=true := by decide +kernel

def bad883 : List Nat := b883_0
theorem ok883 : d883.checked bad883=true :=
  h883_0

def codes885 : Array Nat := (wordBlock 8 60 0xe1e10000e1e10000e1e100000000000000000000000000000000000000e1000000e1000000e1000000e1000000e1000000e1000000e1000000e10000 ++
      wordBlock 8 4 0xe1e10000).toArray
def d885 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0xccc000044444444 ++
      wordBlock 1 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b885_0 : List Nat := wordBlock 24 12 0x4d684f4d68544d82c75d22925d28185d281e615e15615e1f616de3acea04bb82eec2e225
theorem h885_0 : d885.checked b885_0=true := by decide +kernel

def bad885 : List Nat := b885_0
theorem ok885 : d885.checked bad885=true :=
  h885_0

def codes902 : Array Nat := (wordBlock 6 32 0x25025000000025025000000000000000000000000000000).toArray
def d902 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1)]
  ⟨[.tip,.run,.mark,.run,.mark],[2,49,14,49,14],(wordBlock 1 32 0x50500000).toArray.map (fun i => commands[i]!)⟩

def b902_0 : List Nat := wordBlock 19 3 0xa5ff8ed1ed1a85
theorem h902_0 : d902.checked b902_0=true := by decide +kernel

def bad902 : List Nat := b902_0
theorem ok902 : d902.checked bad902=true :=
  h902_0

def codes1058 : Array Nat := (wordBlock 8 60 0xa143a14300000000a143a143a143a1430000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1058 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed .zero (.low 4)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 2 60 0x990099990000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1058_0 : List Nat := wordBlock 22 24 0x12cbc0d07f835cca156f55259764dcfcc683fa5a50394b17b5715f55d2e35b49d1ac389ef1327bd22fe7f388a0cf6344d90918ef24ceece44b3215c28958d92db78f
theorem h1058_0 : d1058.checked b1058_0=true := by decide +kernel

def bad1058 : List Nat := b1058_0
theorem ok1058 : d1058.checked bad1058=true :=
  h1058_0

def codes1060 : Array Nat := (wordBlock 8 60 0xa10b0000a10b0000a1650000a1650000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1060 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0xb0b09090000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1060_0 : List Nat := wordBlock 22 36 0xd6fc022fd00a1f4428a1d09865038db412fcc04c3c812aa8445f9912e1a45037125e3f497cd12411d486e6525ac34a011d8d679e4d10f902e1e4a1979fce2283e90a272f28e7c4a6a932a8b64a89c62b083073750dcdf8f73ce41cf76473f031d00a4
theorem h1060_0 : d1060.checked b1060_0=true := by decide +kernel

def bad1060 : List Nat := b1060_0
theorem ok1060 : d1060.checked bad1060=true :=
  h1060_0

def codes1061 : Array Nat := (wordBlock 8 60 0x4300430000000000000000c143c143c143c143c10dc10dc10dc10d0000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x430043).toArray
def d1061 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x330000bbbb99990000000000000000 ++
      wordBlock 2 4 0x33).toArray.map (fun i => commands[i]!)⟩

def b1061_0 : List Nat := wordBlock 24 60 0xa3afa3a3b377a234a77a25349734afa5ff77a48daba4d977a608a7a615aba61f9fa62a57a476b3a5ea076c96877bf1687c3d347c44dc7b59d0a69984a6b9aca6c464a68414c3c0108c776c8c7fd88c8cdc8c04948c9c2c8ce7f88cad048c6cb48cb6f8a9f79cb750886fe31c80be3c80d22480dcdc80e794800bd880a37080ef3c7fd33080b1fc8f773fc783fc7292b4740854740cec749fec74ebb8825a1482f1ac833d7883414c9efd9b9f95339f977f9fe0ff ++
      wordBlock 24 40 0x5f5cf95e75c1275ca553e4cd53ef85523b635404f553da1560cec561665d616af561b2291be5e438075c389ef438eac038ed0c636c9463774c638cbc62b8386361dc2b409147e45956360c75b13075bbe875c6a075910884b318854ab0854f488383e8afc8b08699ef86af5f86cf87868f379423eba28073
theorem h1061_0 : d1061.checked b1061_0=true := by decide +kernel

def b1061_1 : List Nat := wordBlock 23 53 0x114d483da248b9737177a3a2d2dac5cd3c0b503416a6882d60f85ad760b4ad8259b04cbcda1979fdb281b6514d44af86b0616bc0c2e9e179d723da241b54e3b6f5936d2da8da6c29b5824b69db86d40ccda8f61b49802cb1e959692eb2e7cd630ecacaf3b602e2cce6d159d71c33fa0467f5f296bc6186442b42a71680a9ed02aada18c3344479681740d040e1a095ab402a16f86acdf5925
theorem h1061_1 : d1061.checked b1061_1=true := by decide +kernel

def bad1061 : List Nat := (b1061_0 ++ b1061_1)
theorem ok1061 : d1061.checked bad1061=true :=
  (PointBits.Chart.checked_append _ h1061_0 h1061_1)

def codes1066 : Array Nat := (wordBlock 8 60 0xa10000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xbc10b0000000000000000000000000000a10ba10ba10ba10ba10ba10b0000a10ba10ba10ba10ba10b000000000000a10b00000000 ++
      wordBlock 8 8 0xb).toArray
def d1066 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero, .directed .zero (.low 6)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x400000000000000 ++
      wordBlock 2 60 0x2e0000000666666066666000600 ++
      wordBlock 2 8 0x2).toArray.map (fun i => commands[i]!)⟩

def b1066_0 : List Nat := wordBlock 24 60 0x740fec749a6774be6374bfeb74c23774c60b74feb375afb875e16c75e23075e54075e604764c9c76962c769878769ac4769d1076ce10781ec7789e0879ec8c772903773c407748907771d37788da779429b59ff4bbedcbbbee0ebc8937be4857c2ffe4c3000fc43160c70f73c8ded0cbd640cbd696cc3c14cc6d24cc6d4fcfe9dcd386acd54380d543d6d77933d8c71cdb27d8db2803dd4524dd82ffdd8342e0fbfce17d70e2d073e2d0b6e396bfe3fe34e3fe8a ++
      wordBlock 24 40 0x8e3363917b4792c78f92e7b7931a3f931ed7979f4497a19097a3dc97a6289a68109a94789a9da89b221c9ccbbc9c8cf49cefb89cf38c9d01549d26d89d5d349d92cca308d4a3d47ca3f878a40020a40a14a4dcb0a4e458a51d00a6a12ca681c8a6e17ca6fb84a7001caa258caa65dcaa7fe4aa8914abf274
theorem h1066_0 : d1066.checked b1066_0=true := by decide +kernel

def b1066_1 : List Nat := wordBlock 24 60 0x38e56439577839660435d00842b3e047455047455f47457d47dbed461f194b5f8950b29050b29f50b2bd51dfd94e60d5539469543a655696a15d01815f6d445f6d535f6d7161c8405edf4c63876065c4f16715b46d6b416eb2386f55413e35e83e6ead3ed4813f05594016ad40330c7e817c7e82407e85507e86147ff40c804780805f3c816d808568738569fb856c4785701b88de4788f47b891e978b45d78ceaef8cb8678d0b178d3d9f8d3feb8df18b8e133b ++
      wordBlock 24 40 0x1ee12d1f10a51d1d752237012237c5223b99223ad522572922aa7522dcfd22fd2522e4a522e6f123e3992405492425712434e925f71927613d276d5528b99d28d9c528c14528c5dd2a8c092a8ccd2a90a12a8fdd2ae6c52b2715301909306c7d3084392d7d69324a20324d303251c8324eb8343f3b34aa6b
theorem h1066_1 : d1066.checked b1066_1=true := by decide +kernel

def b1066_2 : List Nat := wordBlock 21 49 0xa2d9051d4a29b781518eaab071558fcaad1155657aaf0c15ec022fdda186f70c06b8605a83456d5a5c80e10d57bde43ef061f1630f8eec8a08445106229161145a08bb504dfa66715b33b4319d3f8ceaf1682023424bda22d4d1e052b81115ec49b3674da8a06d2c836988dbb3326d6a076b813b5e55dae66f154f3915a9e854d
theorem h1066_2 : d1066.checked b1066_2=true := by decide +kernel

def bad1066 : List Nat := (b1066_0 ++ (b1066_1 ++ b1066_2))
theorem ok1066 : d1066.checked bad1066=true :=
  (PointBits.Chart.checked_append _ h1066_0 (PointBits.Chart.checked_append _ h1066_1 h1066_2))

end Seven.GateBits.Sparsealpha1betaRevPlan9
