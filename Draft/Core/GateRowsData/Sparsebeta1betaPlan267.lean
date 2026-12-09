module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan267

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes3894 : Array Nat := (wordBlock 8 60 0x81810000818100000000000000000000818100008181008100810081008181a3810981a38109008100810081008181a3810981a38109 ++
      wordBlock 8 4 0x0).toArray
def d3894 : Chart :=
  let commands : Array Action := #[.directed (.low 3) .zero, .directed .zero (.low 3), .directed (.low 1) (.high 4), .empty]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0xfff5f5fffff5f5dddd6464dddd6464 ++
      wordBlock 2 4 0xff).toArray.map (fun i => commands[i]!)⟩

def b3894_0 : List Nat := wordBlock 23 60 0x4e0198983eb9307d025f4e24be9b497d35127720a4ee3b45c5f88b8bb90ee3021dc5241ab888356d8fe7941fcf1a3d91187b21f8ee0f81dc1e23976a872ed18ddebb1bbd5a3390b8672100cd2c319a56f334ad45e60d8bcc18969197290da6521aa49c01b93800d24f33649e5c48b97f9172d520d8c641b0e47b2e38f659d1cbe56397c046abae8d574118a1823142945a5128b4a09148712290db449e76893cd1106ca220d8d4397da872f99 ++
      wordBlock 23 40 0xa631914c62b26fbb74df74499e1a533c2a25f51b4bea0c95c7352b8dc24ee7f49dcd491acc52358e23e7e347cf9c8777a50eef121655342ca98855fb50abf31f4c3d3e9850753708ea6d69d3dae3a7b3260734ec0e5f579832af30625a464eb0f2c561e43ac1c93583912b0717d401082700da
theorem h3894_0 : d3894.checked b3894_0=true := by decide +kernel

def b3894_1 : List Nat := wordBlock 24 60 0x97031c94f4b2903cba903c908ff5cd8ff5bf8bdc61890d44890d2888a74488a6f08809018808d78199e38199ab80da037a6d227a6cdc7a48587a48207651f27651ac731bba731b9e710ee0710e8c6c55076c54f96382fd6382ef627c61627c536175c56175b7606f29606f1b5f688d5f687f5e61f15e61e35d5b555d5b475c53835c53675b4ce75b4ccb5a464b5a462f593faf593f935839135838f757327757325b562bdb562bbf5530b855309c533b9e533b82 ++
      wordBlock 24 23 0xc217e0c217c4bb0d25bb0cedb6f1f3b6f1adb3bb9ab3bb62acf508acf4faaa7f7baa7f27a5c83ca5c820a4c152a4c1289e54a09e5492976c27976bfd97257397252d970370
theorem h3894_1 : d3894.checked b3894_1=true := by decide +kernel

def bad3894 : List Nat := (b3894_0 ++ b3894_1)
theorem ok3894 : d3894.checked bad3894=true :=
  (PointBits.Chart.checked_append _ h3894_0 h3894_1)

end Seven.GateBits.Sparsebeta1betaPlan267
