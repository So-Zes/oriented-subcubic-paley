module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan281

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes4438 : Array Nat := (wordBlock 8 60 0xe30000e3000000000000000000000000e30000e3000000000000000000000000e30000e3000000000000000000000000e30000e300000000000000 ++
      wordBlock 8 4 0x0).toArray
def d4438 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0x480048004800480 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4438_0 : List Nat := wordBlock 24 9 0xc59f58be563fb005bb32c6ff32c5a832bc1532b96732aa4632a641
theorem h4438_0 : d4438.checked b4438_0=true := by decide +kernel

def bad4438 : List Nat := b4438_0
theorem ok4438 : d4438.checked bad4438=true :=
  h4438_0

def codes4440 : Array Nat := (wordBlock 8 60 0xe30000e3e3000000000000e3e3000000e30000e3e3000000000000e3e3000000e30000e3e3000000000000e3e3000000e30000e3e3000000000000 ++
      wordBlock 8 4 0xe3e30000).toArray
def d4440 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 1 60 0x4c0c4c0c4c0c4c0 ++
      wordBlock 1 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b4440_0 : List Nat := wordBlock 24 39 0xc87151c8426cc7161dc18419c02018c003f5b77bc9b35668b31e22b288a6a93597a20dd1623e325c1a5455db1955493f5479f4546732545dd1544b0f53e53e4c321c477e83471b8e47122d46eca946e34846013b4500f540887e4062fa405038402ab43fbe5e3f5f123ed2f032c2f932bd6a32a8f2
theorem h4440_0 : d4440.checked b4440_0=true := by decide +kernel

def bad4440 : List Nat := b4440_0
theorem ok4440 : d4440.checked bad4440=true :=
  h4440_0

def codes4460 : Array Nat := (wordBlock 8 60 0xa1e3000000e3000000e3000000000000000000000000000000000000a1e30000a1e3000000e3000000e3000000000000000000000000000000000000 ++
      wordBlock 8 4 0xa1e30000).toArray
def d4460 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x901010000000009090101000000000 ++
      wordBlock 2 4 0x90).toArray.map (fun i => commands[i]!)⟩

def b4460_0 : List Nat := wordBlock 24 60 0xa94269a91a06a8f482a8c940a85017a83bcda8136aa7c2a4a7497ba73531a70ccea6bc08a676bea642dfa62e95a62bb6a60632a5e0aea5b56ca57022a53c43a527f2a4ff8fa4aec9a435a0a42156a3f8f3a3a82da38b46a32f04a31abaa2f257a2cfb2a2a191a22868a2141ea1ebbba19af5a121cca10d82a0e51fa09459a01b30a006e69fde839f8dbd9f14949f004a9ed7e79eb5429e8fbe9e87219e6a3a9e0df8369d7c368d6834feb234f6a833b4b833a752 ++
      wordBlock 24 40 0xb983d4b9330eb8b9e5b8a59bb87d38b82c72b7b349b79effb7769cb725d6b6acadb69863b67000b61f3ab5f9b6b5a611b591c7b56964b5189eb49f75b48b2bb462c8b45d0ab41202b3ec7eb3c6fab398d9b084f2ac563dac2ddaabdd14ab63ebab4fa1ab273eaad678aa5d4faa4905aa20a2a9cfdca956b3
theorem h4460_0 : d4460.checked b4460_0=true := by decide +kernel

def b4460_1 : List Nat := wordBlock 24 8 0xc2fbf3bcd456bab2d3ba8a70ba39aab9eea2b9c081b9ac37
theorem h4460_1 : d4460.checked b4460_1=true := by decide +kernel

def bad4460 : List Nat := (b4460_0 ++ b4460_1)
theorem ok4460 : d4460.checked bad4460=true :=
  (PointBits.Chart.checked_append _ h4460_0 h4460_1)

def codes4462 : Array Nat := (wordBlock 8 60 0xa10000000000000000000000000000000000000000000000a100000000000000a1000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0xa100).toArray
def d4462 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x20000020200000 ++
      wordBlock 1 4 0x2).toArray.map (fun i => commands[i]!)⟩

def b4462_0 : List Nat := wordBlock 24 6 0x9500b395009e8f9d2f8f9d2880a7c880a7ba
theorem h4462_0 : d4462.checked b4462_0=true := by decide +kernel

def bad4462 : List Nat := b4462_0
theorem ok4462 : d4462.checked bad4462=true :=
  h4462_0

def codes4466 : Array Nat := (wordBlock 8 60 0xe30065a1000000a1000000e3a10000e3a10000e3a10000e3a1000000e3006500e30065a1000000a1000000e3a10000e3a10000e3a10000e3a10000 ++
      wordBlock 8 4 0xe30065).toArray
def d4466 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x234040909090902323404090909090 ++
      wordBlock 2 4 0x23).toArray.map (fun i => commands[i]!)⟩

def b4466_0 : List Nat := wordBlock 24 36 0xc26787bbaca4ba7d9db5eff3b5e446b5e320ad3049a93b54a667d0a65944a6575aa3a3f7a2bd83a2b794a2b54860a5bd5de1b95cb0c857261251dbd05105dc4fffc54d98a148a986454f6f42a6aa4135ed3e168a3c56583a4a5b395cb5382de535d04c2baa9a24ea7d16636f
theorem h4466_0 : d4466.checked b4466_0=true := by decide +kernel

def bad4466 : List Nat := b4466_0
theorem ok4466 : d4466.checked bad4466=true :=
  h4466_0

def codes4468 : Array Nat := (wordBlock 8 60 0xa100000000e3000000000000a1e3a10ba1e300000000000000e30000000000000000000000a1000000a100a10000000000a100000000000000000000 ++
      wordBlock 8 60 0xe3000000000000a1e3a10ba1e300000000000000e30000000000000000000000a1000000a100a10000000000a100000000000000000000a100a100 ++
      wordBlock 8 8 0xa100a100a1000000).toArray
def d4468 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x402000676000200000101100100000 ++
      wordBlock 2 60 0x200067600020000010110010000044 ++
      wordBlock 2 8 0x4440).toArray.map (fun i => commands[i]!)⟩

def b4468_0 : List Nat := wordBlock 26 60 0x5ecbba17a73545d9f99574292f5d0a0e96e47345a8b31166f67b59bd24564051c58e523d621d67586b36d5acdd55670c114a3d64528ede9456450513cf113af6bc4e178c5385d9e4cb07712b4eb54ad363d26728c49645e523688048a8ca521c2114812b910a2a67428a5c9084a8c41e3be0f1dc873c76d84e930fb3a13f8cd7590835d5c78d523703548928d27ff43483da0d0b839342dd10ced85e3387328cc77e432e5b30acdac22b36a989091ca242470c8b1f2815beafc56fab113507542e5328 ++
      wordBlock 26 40 0x9fe20867bd1399e448c2790f829e43352790a269e41de27904ca9e4087278ff6e9e3f30278fa129e3dd9278f4b69e3c82278ef5a9ce718e7313df9be93d66ed3559b4dc366d2ebe94baf823a2a4088351c61d3e4c7e929e1e1356377d85fdc89404701ca258f1d056343f358adfc262b7a7182cdb560848917daec75f43b0d7d0dce
theorem h4468_0 : d4468.checked b4468_0=true := by decide +kernel

def b4468_1 : List Nat := wordBlock 26 60 0xa570cf695c08fa56f78695bb33a56e21695b5d7a56cca695b07ba56b73695ab1fa56a1c691a618a41d70a905569a3e63828e688aa2082268643bea190442863e62a18eed2863906a18d9628633aaa18c3f2862e4ea18ae828628f2a189912862396a1883a28556c8a1099ca8410d1a10388e840b75a10231e840619a100dae8400bda0ff83e83fb61a0fe2ce83f605a0fcd5e83f0a9a0fb7ee7faaf79fea1267fa59b9fe8bb67fa03f9fe76467f9ae39fe60d67f95879fe4b667f902b9fe35f67f8acf ++
      wordBlock 26 40 0xa8b9d96a2e4b7a8b8826a2df5ba8b72b6a2d9ffa8327a2a0c73aa831232a0c1dea82fcc2a0bc82a82e752a0b726a82d1e2a0b1caa82bc72a0ac6ea82a702a0a712a80200e9c9f64a71903a9c6160a717aca9c5c04a71655a9c56a8a714fea9c514ca713a7a9c4bf0a71250a9c4694a710f9a9c4138a6945ea95cb47a57226695c5eb
theorem h4468_1 : d4468.checked b4468_1=true := by decide +kernel

def b4468_2 : List Nat := wordBlock 26 60 0xb6fb742da3c16b68e5a2da36bab68d032da315eb68bac2da2c02b68a552da26a6b688fe2da214ab687a72da1beeb686502d8472db5758f2d5d38eb574382d5ce32b572e12d5c8d6b5718a2d5c37ab570332d5be1eb56edc2d5b8c2b56d852d5b366b555edecf3d75b3ceb1ecf3819b3cd5aecf32bdb3cc03ecf2d61b3caacecf2805b3c955ecf22a9b3c7feecf1d4db3c6a7ecd2aceac48e52aa4a1ba9b85f2a6a0caa98beaea49392a8bf356a2fa27a8bdde6a2f4cba8bc876a2ef6fa8bb306a2ea13 ++
      wordBlock 26 22 0xc850317006ffeba76f9ee83d20b8a2516e21578b869c1ede6ed5b71bc0edc6c55b71a69edc66f9b71912edc619db717bbedc5c41b71664edc56e5b7150dedc5189b713b6edc4c2d
theorem h4468_2 : d4468.checked b4468_2=true := by decide +kernel

def bad4468 : List Nat := (b4468_0 ++ (b4468_1 ++ b4468_2))
theorem ok4468 : d4468.checked bad4468=true :=
  (PointBits.Chart.checked_append _ h4468_0 (PointBits.Chart.checked_append _ h4468_1 h4468_2))

def codes4470 : Array Nat := (wordBlock 8 60 0xa1e30000a1e30000000000000000000000000000000000000000000000000000a1e30000a1e3000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d4470 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x9090000000000000909000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4470_0 : List Nat := wordBlock 24 12 0xb55427b4e39baa2af9a96f65a0a225a07ca160ca4c5d88a35cf88f5688304d1ee548745e
theorem h4470_0 : d4470.checked b4470_0=true := by decide +kernel

def bad4470 : List Nat := b4470_0
theorem ok4470 : d4470.checked bad4470=true :=
  h4470_0

def codes4474 : Array Nat := (wordBlock 8 60 0xa1000000a1e30087a100000000000000e3a1000000000000e3a10000a1e30087a1000000a1e30087a100000000000000e3a1000000000000e3a10000 ++
      wordBlock 8 4 0xa1e30087).toArray
def d4474 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x406340009000906340634000900090 ++
      wordBlock 2 4 0x63).toArray.map (fun i => commands[i]!)⟩

def b4474_0 : List Nat := wordBlock 24 30 0xc663cebf9b07b81f9fb6104cb5d773b5d527b27b32ab16c8a693d6a692b0a67751a2ffbd9ef2b39ef0c99ee3c5612d7260c8935a3a7b58dc0455e4914bcfef49863b462b7b4011cf3294d9326d0632628131fd3c2a87011b15e6
theorem h4474_0 : d4474.checked b4474_0=true := by decide +kernel

def bad4474 : List Nat := b4474_0
theorem ok4474 : d4474.checked bad4474=true :=
  h4474_0

def codes4476 : Array Nat := (wordBlock 8 60 0xe30000a1e3000000e3000000a100a100a1000000a100a100a10000a1e3000000e30000a1e3000000e3000000a100a100a1000000a100a100a10000 ++
      wordBlock 8 4 0xa1e30000).toArray
def d4476 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x206020111011106020602011101110 ++
      wordBlock 2 4 0x60).toArray.map (fun i => commands[i]!)⟩

def b4476_0 : List Nat := wordBlock 24 36 0xc81898bfde05ba525bba4a51b8ad12b8aa64b313f0ab5cd6ab54ccaaa63caa98d6a4b20aa4acaea4540fa4516163481060b78a5ac5d3593be95485b85484c352b7964fa3c24cd3dd49c00947484b474725448ba04301b64067f14066073d3d5f3aacd9309d6e2adb391c3190
theorem h4476_0 : d4476.checked b4476_0=true := by decide +kernel

def bad4476 : List Nat := b4476_0
theorem ok4476 : d4476.checked bad4476=true :=
  h4476_0

end Seven.GateBits.Sparsebeta1betaPlan281
