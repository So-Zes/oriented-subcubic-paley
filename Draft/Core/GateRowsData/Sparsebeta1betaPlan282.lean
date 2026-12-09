module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan282

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes4484 : Array Nat := (wordBlock 8 60 0xe30000a1e30000a1e300000000000000000000000000000000000000e3000000e30000a1e30000a1e3000000000000000000000000000000000000 ++
      wordBlock 8 4 0xe30000).toArray
def d4484 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x109090000000001010909000000000 ++
      wordBlock 2 4 0x10).toArray.map (fun i => commands[i]!)⟩

def b4484_0 : List Nat := wordBlock 24 15 0xb5710fa9c02fa0ca8a5e44df5de4675dd7015db677572b6e5710a256f88456d0e548a17c489168484e6a47fdd5
theorem h4484_0 : d4484.checked b4484_0=true := by decide +kernel

def bad4484 : List Nat := b4484_0
theorem ok4484 : d4484.checked bad4484=true :=
  h4484_0

def codes4486 : Array Nat := (wordBlock 8 60 0xa1e300000000000000e30000a1e30000000000000000000000000000e3a10000e3a1000000000000a1a1000000000000000000000000000000000000 ++
      wordBlock 8 60 0xe30000a1e30000000000000000000000000000e3a10000e3a1000000000000a1a1000000000000000000000000000000000000a1e30000 ++
      wordBlock 8 8 0xa1e30000a1e30000).toArray
def d4486 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x600020600000009090005000000000 ++
      wordBlock 2 60 0x2060000000909000500000000060 ++
      wordBlock 2 8 0x6060).toArray.map (fun i => commands[i]!)⟩

def b4486_0 : List Nat := wordBlock 25 60 0x82b60d4146eda08fa7704320281d3553eecc2df76552fbb2167dd890bd06ba9e3e196f09721783777bc07a2ddedd4cef0370776d9f3ba2b69db96f0edc62476c43a3b57661d6a7a8eae89e7560363a9c021d28cd6e8db35745981ba18a7dcea610e72e17737435b85ca3dc294bae0f9f96ebff63737c91b96de4db22216d7cf7b6aa62dade7f4d54fd5697c4634ad63da51558d1684f688930b3b76e99d357ace6fda66a2a23334145991aa8cc6271659ee5b2b34fd950a26ca56f4 ++
      wordBlock 25 40 0x9c8cafcbdbdca5a94372c665695e2c74ae757255947b28e0d4939ed349a2aae4cce832616dd92bb0ac93180a457133206054902fafc7b7d8a3dbd3d1edd788f6e72c435006212209106628882dc3c3aa78a18d5750bbc8785ca2ac2d0fc614831709ae2a84aee3422f3fa109fd107a1b583bcc1c1ca47e0c84ff05944c
theorem h4486_0 : d4486.checked b4486_0=true := by decide +kernel

def b4486_1 : List Nat := wordBlock 26 60 0x60a466d81f0d3607228580f582600d251800c625feeff97f4f165f3ec2d7b34445e49b6d7683c15da0cb97508bd5ba59c9690f8f59af12564ed485906a25637b7d58d4d2d6302e7588a07d6041f457f65bd5f890b57ba10d5e0d4d56fff9159cdbc567325955d39c5574dad55d27655745414a462f5247db5487ea552159cd483431520c61d481c1051e0d51456f08514bad5450683512d87d43b3b950550d94113e3503aec5409b4d4fd1b353f067a4fb79213e8de44f726d53d33434f441b53b968f ++
      wordBlock 26 40 0xb81f416e07ca3b81d886dfd559b7eb49edb0ad0b5e54b6d7949ab2ebd46aefff8abbfc0eaef62eab36e6eacc100ab2ff6aacbee5ab2fad2acb369ab18c169b25f1a69ef229a7ad3a50042a93ffe4a4ff3a68c3ff9a30fd9a8c3ed3a30f9028c3078a30211a8bb7e2a0987267b626a9ed85118f44a462d3e258552f260d2a1182d86f
theorem h4486_1 : d4486.checked b4486_1=true := by decide +kernel

def b4486_2 : List Nat := wordBlock 26 7 0x31d5493c1b84bee3e47db8f8faae3e254b81fa36e07d98
theorem h4486_2 : d4486.checked b4486_2=true := by decide +kernel

def bad4486 : List Nat := (b4486_0 ++ (b4486_1 ++ b4486_2))
theorem ok4486 : d4486.checked bad4486=true :=
  (PointBits.Chart.checked_append _ h4486_0 (PointBits.Chart.checked_append _ h4486_1 h4486_2))

def codes4488 : Array Nat := (wordBlock 8 60 0xa1e30000000000000000000000a1000000a100000000000000000000a1e30000a1e30000000000000000000000a1000000a100000000000000000000 ++
      wordBlock 8 4 0xa1e30000).toArray
def d4488 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x600000101000006060000010100000 ++
      wordBlock 2 4 0x60).toArray.map (fun i => commands[i]!)⟩

def b4488_0 : List Nat := wordBlock 24 21 0xc3e906bd9396b95892b0fb7fabbd4ea1588a5f60ec5e5d5d5e5c995e5b735e5ae0590b1a5704035703d25702dd5701b74c739648640a4863a8486315486220
theorem h4488_0 : d4488.checked b4488_0=true := by decide +kernel

def bad4488 : List Nat := b4488_0
theorem ok4488 : d4488.checked bad4488=true :=
  h4488_0

def codes4492 : Array Nat := (wordBlock 8 60 0xb0000000000e3000000000000000000000000000b00e3000000000000000000a1000000000000000000000000000000000000000000a10000 ++
      wordBlock 8 60 0xe3000000000000000000000000000b00e3000000000000000000a1000000000000000000000000000000000000000000a1000000000000 ++
      wordBlock 8 8 0xb).toArray
def d4492 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x30020000003200001000000000010 ++
      wordBlock 2 60 0x2000000320000100000000001000 ++
      wordBlock 2 8 0x3).toArray.map (fun i => commands[i]!)⟩

def b4492_0 : List Nat := wordBlock 25 27 0x60a960f047acd63e9bcb1da5c51cc296899f91430bad931e95497921a1eb2150d45df837825bcb7651d995f8e809426af36e3513125a023cabab2104de1f2216c1e0bbcccc4a109019f9218046abc0234f0011a0a
theorem h4492_0 : d4492.checked b4492_0=true := by decide +kernel

def bad4492 : List Nat := b4492_0
theorem ok4492 : d4492.checked bad4492=true :=
  h4492_0

def codes4494 : Array Nat := (wordBlock 8 60 0xe30000a1e3000000000000000000000000000ba1e3000000000000a1a1000000a1000000e300000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xa1e3000000000000000000000000000ba1e3000000000000a1a1000000a1000000e30000000000000000000000000000000000000000000000e30000 ++
      wordBlock 8 8 0xe3000000e30000).toArray
def d4494 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x10900000039000a020100000000000 ++
      wordBlock 2 60 0x900000039000a02010000000000010 ++
      wordBlock 2 8 0x1010).toArray.map (fun i => commands[i]!)⟩

def b4494_0 : List Nat := wordBlock 25 60 0x9814f04bf79da5d39692e74e5973a5a4b9cfc25ce77f2aa42691324748152a23c5b851a00638cf18b45fc1f62f1bd51742808b993644f42c623c73b114e2088363a439723a147984ff41f47f8e1fbfc05cdfdce74fcd7547d6b76be4d395f16f10f4b2867a338e3cffbe1e3de24edcf4672923d3948e15c96c12e488ac71b23438d8f55c511bae22e2370471ab8078f5bdbdf0deddd26f3f27b786ef1b89228dbfe716d2f41b68e4b96ff78cb7fbbf4bb86fa5dc344c761c263b0cc ++
      wordBlock 25 40 0xbe581a5ea813aed010574537cba130fdc0396edfd14d6e561fb60ca0daf9a1ed6312769d6a1b407d35a03b8ad01d01680dbcb3cb715989a6ec40d9f59c737abcd32d5db422ae09d156f782aab2c6d3cb5c29a3b154ce2f7a596e5d2c205a949ebf483f79a20fd6cec0cba7168453859689b4e16cd9260a6725cb3229b6
theorem h4494_0 : d4494.checked b4494_0=true := by decide +kernel

def b4494_1 : List Nat := wordBlock 26 60 0xbe535baf94598ba363c6e8d085b927eb6e090edb7a46b6de8107b724522dc8134b285e7eca081eb1ffeaac7f838b0f61b2c1d896aff6d02bfd831abb690aab4693aacfbbea93ca0aa4bc26a50f3da8c88a6a3075da51c33a90a571a4257c28e860aa29cdc68a663ea1984f28653d69d7d25675ec299cfb16a73dcd99c733ce71ccc19bf29ca6fbcdb9b6b49e6dac919ae743e6b9cab63c91f98d85b863392fd8ad4d9629c91988d258620f36d86b50d6195495849ff9611416d844ff961139c5844e0f ++
      wordBlock 26 14 0xc788d2f1c20fcc704d971a10e4c600f6f17f399c580ddb15feafc16482305899cc05c762fd57cdbf52812fb3a1e
theorem h4494_1 : d4494.checked b4494_1=true := by decide +kernel

def bad4494 : List Nat := (b4494_0 ++ b4494_1)
theorem ok4494 : d4494.checked bad4494=true :=
  (PointBits.Chart.checked_append _ h4494_0 h4494_1)

def codes4500 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e30000e3a10000e3a10000e3a10000e3a1000000e3000000e3000000e3000000e30000e3a10000e3a10000e3a10000e3a10000 ++
      wordBlock 8 4 0xe30000).toArray
def d4500 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x202020909090902020202090909090 ++
      wordBlock 2 4 0x20).toArray.map (fun i => commands[i]!)⟩

def b4500_0 : List Nat := wordBlock 24 27 0xb59011b57545a9ce59a9c0f3a0e30aa0d2f69b49309913c39885bf60a9915f25f75de6205dd60c5cb71958bab457303757100f5301164da3ec4cd96648ab0e4890424643ab405f8e373919354bd533d294
theorem h4500_0 : d4500.checked b4500_0=true := by decide +kernel

def bad4500 : List Nat := b4500_0
theorem ok4500 : d4500.checked bad4500=true :=
  h4500_0

def codes4510 : Array Nat := (wordBlock 8 60 0xa100000000000000a10000000000000000000000000000000000000000000000a100000000000000a10000 ++
      wordBlock 8 4 0x0).toArray
def d4510 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x40400000404 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4510_0 : List Nat := wordBlock 23 6 0x28b884d16bad844c4d088de1d1f313a33aa
theorem h4510_0 : d4510.checked b4510_0=true := by decide +kernel

def bad4510 : List Nat := b4510_0
theorem ok4510 : d4510.checked bad4510=true :=
  h4510_0

def codes4512 : Array Nat := (wordBlock 8 60 0xa100000000000000a10000000000000000000000000000000000000000000000a100000000000000a1000000000000 ++
      wordBlock 8 4 0x0).toArray
def d4512 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x404000004040 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b4512_0 : List Nat := wordBlock 23 3 0x1890136e27634c4ff8
theorem h4512_0 : d4512.checked b4512_0=true := by decide +kernel

def bad4512 : List Nat := b4512_0
theorem ok4512 : d4512.checked bad4512=true :=
  h4512_0

def codes4518 : Array Nat := (wordBlock 8 60 0xe3000000e3006900e300000000000000a100000000000000a1000000e3006900e3000000e3006900e300000000000000a100000000000000a10000 ++
      wordBlock 8 4 0xe30069).toArray
def d4518 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5), .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 2 60 0x202320001000102320232000100010 ++
      wordBlock 2 4 0x23).toArray.map (fun i => commands[i]!)⟩

def b4518_0 : List Nat := wordBlock 23 18 0x306a5b5905e6a58be34a826e89cacd0b2ca93b15111474a21f3c4347938392acf562f9e87093cdc5474a4a08ade48998b50b659d
theorem h4518_0 : d4518.checked b4518_0=true := by decide +kernel

def bad4518 : List Nat := b4518_0
theorem ok4518 : d4518.checked bad4518=true :=
  h4518_0

end Seven.GateBits.Sparsebeta1betaPlan282
