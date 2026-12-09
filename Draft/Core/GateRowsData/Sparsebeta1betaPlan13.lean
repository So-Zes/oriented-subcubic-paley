module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan13

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes361 : Array Nat := (wordBlock 8 60 0xa10ba10ba10ba10ba10ba10ba10b000000000000a10b0000a10ba10b0000000000000000a10000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xb0000000000000000000000000000000b00000000000000000000000000000000000000000000000000000000000000000000a10ba10b ++
      wordBlock 8 8 0xa10b00000000).toArray
def d361 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x666666600060660000400000000000 ++
      wordBlock 2 60 0x2000000020000000000000000066 ++
      wordBlock 2 8 0x600).toArray.map (fun i => commands[i]!)⟩

def b361_0 : List Nat := wordBlock 23 60 0x759aece94579d11553944076e6a5cd64fa9a236f33bd2767463ec3601d847f32d4a7755f6cea79e794dc7527ae314f5c269eb8113cb8323f42f47e3c68efa5d1d493a35367467bee8ce57d152b91fb7e63daf447408f8e19c31a06fa33f3ec583354b065b960ca82c029e5028c8a032f1385d7240f6447f3e88e90d11c762238a2c3591646b21d8d642c1a6c8c2f4c18505530a060e12a8dc24a63848a0f08e93e11cad412c15c25259048dca ++
      wordBlock 23 40 0xb29f355bd12ab43c955321aaa302546b43e8d561d09d43a0f8af3f4f3a6c3e24d83f09ae18d316f1e620dfcc10bf97a0df2f388e46023479fb28f37bd1cea8a383ab451c928962c512b63a1d2c6c3a0f587340f0c3d6a1812b415a1e816e350046e9fbb33becf567c6206efc81ddebffbada7a
theorem h361_0 : d361.checked b361_0=true := by decide +kernel

def b361_1 : List Nat := wordBlock 24 60 0x9db1119d57559d53819b72d99aeb559a9dfb9a9dd9951acd950eb591f57f91f55d91c79b91c78a8f39b28f0afe8e02218dffd58dcc898db7198d61598d4be98d47518b2aa1893e55891f1f891f0e84281e8421e1825452813fee805fa5805f807dbb8e7d93c970b6b770acc3700b376f31c76c9dcf6c86d76a63426a5a12690c426713b6661df2660b926215476161f6615d5e5f425e5f05e25e5e365ddd965dd8fe5d7d335d758b5d4f3e5b24de5af62a595742 ++
      wordBlock 24 40 0xc076f2c0483ebf95dabf6042bf5baabbbb01bbb8b5baf63dba8a49b669b9b64fb1b61eb1b5de61b5dc15aef8ceadad55ad2a41ac4ad9ac4ab4ac3f57ac3f35a838caa818a2a7d852a7ad72a7a99ea72385a71125a4ff72a4fadaa368f7a368e6a351f9a351d49f6f459f648d9eeea59ee3ed9edc459dcb19
theorem h361_1 : d361.checked b361_1=true := by decide +kernel

def b361_2 : List Nat := wordBlock 24 49 0xe410d5e3ef25e3ba6ee2f679e2595de251b5e1b831e1b115df7219df5811de5fd9de3435dd5a29dd3b61dc03e2dac4a9dac011da1929d982bad97e76d91592d8e6ded6abc1d694c9d50745d50371d4a235d4698dd02be5d01985ce1eadcdfe85cdfab1cc65cacc2895cb9ae6cb9712ca43e6c9b935c91763c913d5c7f705c7e4a5c78e3ec75596c4e4d6c4a2fec2e4a2c2e00a
theorem h361_2 : d361.checked b361_2=true := by decide +kernel

def bad361 : List Nat := (b361_0 ++ (b361_1 ++ b361_2))
theorem ok361 : d361.checked bad361=true :=
  (PointBits.Chart.checked_append _ h361_0 (PointBits.Chart.checked_append _ h361_1 h361_2))

end Seven.GateBits.Sparsebeta1betaPlan13
