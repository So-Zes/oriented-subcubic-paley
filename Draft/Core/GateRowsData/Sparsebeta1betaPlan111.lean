module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan111

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2052 : Array Nat := (wordBlock 8 60 0x6107610700000000a100000061c361076107610700000000a100000061c361076107610700000000a100000061c361076107610700000000a1000000 ++
      wordBlock 8 4 0x61c36107).toArray
def d2052 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 3) .zero, .directed .zero (.low 3), .directed (.low 1) (.high 5)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 3 60 0x69a00020071a69a00020071a69a00020071a69a000200 ++
      wordBlock 3 4 0x71a).toArray.map (fun i => commands[i]!)⟩

def b2052_0 : List Nat := wordBlock 21 60 0x68fc1b478b162496b10f454a2eaa5165520b0a9054505d7a82e95414b0a0a4e4880fa435c51434e89c4b440d822016503cbe81903404cb201ba0ffcee7fd2038bda9c4964e05da7003f34a339a3c2cce8ee673202bc8195d954adbb656c84132978994944c5022627712d0a8962f82e6c416e060a9b5854d982a4281520f0781183c0341d58e0eab106d980362080d97e0676302bfb8155240999e04b78 ++
      wordBlock 21 40 0xbf7ff5fb542fc9c97e4c9bf1c6df8dcaed96d76a08bb0cb5d80fedfc676f8d7b3d6cd9d5f6bcaf55e423967754b30f249739248ee8eea0475f9228f5f147ae8a32c45195e183730bf0b85b4fc2d52207cf503e6481de640eed9f9fecfca9a7dd8b3ee1a1f601efaeb8
theorem h2052_0 : d2052.checked b2052_0=true := by decide +kernel

def b2052_1 : List Nat := wordBlock 23 60 0x57dc40afb8515c28bab7e6453f0f2a7cc7543747a869334ed01e9d8acd37252a6df494d898c9b0dbd32641a649d54b9260971a092ad5da55aaa4aaabe95553929d6225396d49851492ff7121cce24359743876886f96105e8c20b7bc40739480e71501a372034693f2cfc7e549cf99971f2dd23e3c8c7c6e60f899b1f11df3d65207aca38f55ee9eabdb3b5242768f14eca221d919634ead469d04ccf90e19f0c532170c6418a8c341c9866e2 ++
      wordBlock 23 40 0x8320e3062c56087e7c1091c7ddb76fbb6ddf76323eec6079e5b4f3b5f9e2e993c5bdb77ae9eef5285da9fe3b514e75cb0eeb80adce657b9cb586223b4c43cb18059f3008905d2c7aba4385740aa2e7ea65be606b7c6b16b7d82d6e5959eef0b3d32963481ac67ac580b56b0013d5f8672bf0c2
theorem h2052_1 : d2052.checked b2052_1=true := by decide +kernel

def b2052_2 : List Nat := wordBlock 23 60 0xc9da6993aa1b01b6e603585bf66ff7ec8a2f666ddec77fbd59ed7aae7ef24c0de4425b120b96236bac42a45883f1b019ff602946bbf4dd77d44ae0ced5c0f22abb5a5576b2aae55f55cab693171525edda3b4af47640286f6450dc1aa0a0af413c027ec114fd5749e9e193d2c1e5a7a44b49ec9467af28c4a64a102c93ca9917db322e5f6454ef48a7308f758b1eeb123da0947b41188423d106f0a1bee7c37c7885f4f90be49614cdd429307 ++
      wordBlock 23 40 0xe8c96bd18d7ba2836744dbee7d447cf987b9b3687362cbe5b57bcb659b7e374efc592de5ee3bcb30f764986ec52bdc5189b8985b6dcdc6db861da6cf3b4d98f69a916d350cd977cdb2df876598aecb1bed836e3b0630f37d3f66f7d0cc103d981b1f2c6cbe58992ca14ad941947280cae5003e
theorem h2052_2 : d2052.checked b2052_2=true := by decide +kernel

def b2052_3 : List Nat := wordBlock 24 60 0x83b37b83b0cd83448983433282c12f82bfd88246cb8246ab8242c68242a681ba8981b93281402a813c258122ef8120417f15b77f13097eafa47eab9f7d25ba7d25b57d21b57d21b07d18e37d14de7c854d7c829f7c1f1e7c1b197c164c7c14f57c01e37bff357b9a7b7b9a797b93c87b93c67a95117a910c7a8c437a8aec7a78197a77f97a756b7a754b797178796eca76e0f276de44765db2765b0475f77675f37175570875570375545a75545574e7fd74e6a6 ++
      wordBlock 24 40 0x8df5b98df30b8d033d8d01e68c04248bfd718be8818be8668be5d38be5b88b822d8b7e288b79538b77fc8b65338b628589ef7789ee2089595389595289514989514888f19b88ed9688e8f288e8cd88e79b88e77688d48388d1d586e46986e064855a7f85567a84ba3c84b78e8453ff844ffa83d09583cc90
theorem h2052_3 : d2052.checked b2052_3=true := by decide +kernel

def b2052_4 : List Nat := wordBlock 24 60 0xa06c86a069d8a049c8a011829f81d69f7b239e7c689e78639e5f749e5cc69a45099a425b99deca99dac5993e5c993bae98cf5598cdfe984bfb984aa497d17797cd72964788964383963ecf963d7895c43a95c03594b4e594b38e9333b4932faf932afb9329a49316a29313f492205a922057921c55921c5291a11191a100919fba919fa9918e0f91860590a335909f30901fef901fe0901bea901bdb9017129015bb9002c890001a8e79078e76598e09d98e0882 ++
      wordBlock 24 40 0xb3fd1eb3ea19b3e76badd6c7add570ad549dacd021accecaaabf08aabf03aabb03aabafea83b38a83733a82e7da82a78a7ccaea7ab31a7a72ca72bdda72a86a62df5a629f0a5edaba5bec6a5aac9a5a6c4a5a1dda5a086a4a2e1a4a2e0a49c2ea49c2da18f0da1885aa17340a17092a117cea10d0ea10909
theorem h2052_4 : d2052.checked b2052_4=true := by decide +kernel

def b2052_5 : List Nat := wordBlock 24 28 0xc453f4c45146c358fac246a1c243f3bd1f2fbbb8cbbbb4c6bb3578bb3173ba967dba967aba8e73ba8e70b6fe19b6fb6bb5885bb58704b5756eb56d64b5351eb504feb503a7b4ce1bb4b1f8b46ed6b466ccb3fe75
theorem h2052_5 : d2052.checked b2052_5=true := by decide +kernel

def bad2052 : List Nat := ((b2052_0 ++ (b2052_1 ++ b2052_2)) ++ (b2052_3 ++ (b2052_4 ++ b2052_5)))
theorem ok2052 : d2052.checked bad2052=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h2052_0 (PointBits.Chart.checked_append _ h2052_1 h2052_2)) (PointBits.Chart.checked_append _ h2052_3 (PointBits.Chart.checked_append _ h2052_4 h2052_5)))

def codes2204 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000e300000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d2204 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x88880000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2204_0 : List Nat := wordBlock 24 6 0x9da0039d8fef9c1f019c19a59a43669a38ae
theorem h2204_0 : d2204.checked b2204_0=true := by decide +kernel

def bad2204 : List Nat := b2204_0
theorem ok2204 : d2204.checked bad2204=true :=
  h2204_0

def codes2210 : Array Nat := (wordBlock 8 60 0x65000000004700000047000065000000650000000047000000470000e3e30000e3e30000e3e36565e3e36565e3e30000e3e30000e3e36565e3e36565 ++
      wordBlock 8 4 0x65000000).toArray
def d2210 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .directed (.low 1) (.low 5), .empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x2ababa2a2ababa5a5a50505a5a5050 ++
      wordBlock 2 4 0x2a).toArray.map (fun i => commands[i]!)⟩

def b2210_0 : List Nat := wordBlock 24 60 0xc5254fc23fdbc1289dc12881c12873c12865beb37bbe250dbe1ca9bb5d7db9dddab33e28b327e1b31720b21332b21324b21316b212ecac8f1ca8d98da36b3e92e3d78ee6aa8541fa84ab0a7fd06c787bfb78320b729c4d7277555fd96f5ed2d35b280f591ad755971a54ff6754424b5238bc4fe0454ca75349937f4738c746e4f14658ed44725141136b3fe7123f758a3d41d43ca8b43a2f26321e852b88c729c44e24caa2190f771647b500e35a00bd01007304 ++
      wordBlock 24 6 0xc778ccc73c1cc72d63c52587c5256bc5255d
theorem h2210_0 : d2210.checked b2210_0=true := by decide +kernel

def bad2210 : List Nat := b2210_0
theorem ok2210 : d2210.checked bad2210=true :=
  h2210_0

def codes2212 : Array Nat := (wordBlock 8 60 0xe3e3000000000000e3e3000000000000e3e3000000000000e3e3000000000000 ++
      wordBlock 8 4 0x0).toArray
def d2212 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0xc0c0c0c0 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2212_0 : List Nat := wordBlock 24 6 0xb79905a8ff69a1f2ba55c7564614593fc340
theorem h2212_0 : d2212.checked b2212_0=true := by decide +kernel

def bad2212 : List Nat := b2212_0
theorem ok2212 : d2212.checked bad2212=true :=
  h2212_0

def codes2222 : Array Nat := (wordBlock 7 60 0xcb94000cb94000cb94000cb9400000000000000000000000000000000194065019406501940650194065 ++
      wordBlock 7 4 0x0).toArray
def d2222 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0xfff3333ffffaaaa ++
      wordBlock 1 4 0xf).toArray.map (fun i => commands[i]!)⟩

def b2222_0 : List Nat := wordBlock 24 12 0xba892ca93063a3a81436c39d36c3983483c03483ba33e9d133e9c71e5efb12dc44096e22
theorem h2222_0 : d2222.checked b2222_0=true := by decide +kernel

def bad2222 : List Nat := b2222_0
theorem ok2222 : d2222.checked bad2222=true :=
  h2222_0

def codes2227 : Array Nat := (wordBlock 8 60 0xc3c3000000000000000000000000000000000000 ++
      wordBlock 8 60 0xc3c30000 ++
      wordBlock 8 8 0x0).toArray
def d2227 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 1 60 0xc0000 ++
      wordBlock 1 60 0xc ++
      wordBlock 1 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2227_0 : List Nat := wordBlock 24 12 0xe1ffd6e00855d9cb8dd62857c96364c6320c6fdb8a681c8f5a6d9c58e9a84a1aef41f19c
theorem h2227_0 : d2227.checked b2227_0=true := by decide +kernel

def bad2227 : List Nat := b2227_0
theorem ok2227 : d2227.checked bad2227=true :=
  h2227_0

def codes2228 : Array Nat := (wordBlock 8 60 0xe30000e3000000e300000000000000000000000000000000000000e3000000e300000000000000000000000000000000000000e3000000e3000000 ++
      wordBlock 8 60 0x650000006500000065000000650000000000000000000000000000000000000000000000000000470000004700000000e30000 ++
      wordBlock 8 8 0x0).toArray
def d2228 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.low 2) (.high 2), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 2 60 0x104040000000004040000000004040 ++
      wordBlock 2 60 0x30303030000000000000808010 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2228_0 : List Nat := wordBlock 26 48 0xc779c1b1cb855c4884db0d1f98bef9366fad177be1d1def5aba9b8d32d2db2d60b4eb8e2ccf9f8b317f12c2ae5cadb35feafaa21aae69dea5f2fea4719f285977ea0b23c17d804a5f3a8e97c542a5eef8697b280a5ea47e979fbea59305fd642b6f58e557d62ff4f589a4fd61d32f584f47d4397d64ce3be132f8e84c98b6131ccc84c4dae130a0a84c02a6114b0633c3c0d4db1eb3348f328cfd911
theorem h2228_0 : d2228.checked b2228_0=true := by decide +kernel

def bad2228 : List Nat := b2228_0
theorem ok2228 : d2228.checked bad2228=true :=
  h2228_0

def codes2230 : Array Nat := (wordBlock 8 60 0xe3e30000e3e30000e3e30000000000000000000000000000000000000000000000e300000000000000e30000e3002f00e3000000e3002f00e3000000 ++
      wordBlock 8 60 0x8700006900000000870000690000000000000000000000000000000000000000000000690000000000000069000000e3e30000 ++
      wordBlock 8 8 0x0).toArray
def d2230 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.low 6) (.low 1), .directed (.low 3) (.high 3), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x240240240000000000000000040000040210200210200 ++
      wordBlock 3 60 0x100600100600000000000000000600000600240 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2230_0 : List Nat := wordBlock 26 60 0xa8ea816a35efda67cf6699f393a67ce4a99f387a67ce1a87ce2ca1f1a4a877b8aa1cdbfa873082a1a69ca7ab6fe9eadab67ab6aa9eada927ab6a093aabce4e5feb937276e4ce8c38c8237a31bdd68c49f1a3046ae7e1d125f829417de4cc5f6b21961d070987370a61cb14987219a61c5b89870c2a61c05c96bb4cf5aea85d6b9f5f5ae529d6b89ef5adfcdd6b747f4f323e93cb1bc4daa0a1369d704da4ae13688004d9f5213672904d99f6103177740c2e9ce73f3c39c73c8e0e5e3370a488d9f049 ++
      wordBlock 26 30 0xc5c257b118c65c43840710ab77c335f2afb2745bcd90ceeed68bbbad9feee6b85b79979ede5f3bb785e8ade1433b7724aedd331bb5aaeead6ab2eb5aacb2d6ab24b5aac8ac15644adc6f9ab71158ada17cab428c2a93759aa4d625a8ff886a3f50d
theorem h2230_0 : d2230.checked b2230_0=true := by decide +kernel

def bad2230 : List Nat := b2230_0
theorem ok2230 : d2230.checked bad2230=true :=
  h2230_0

def codes2234 : Array Nat := (wordBlock 8 60 0xe3006500e3006500e3006500e30065 ++
      wordBlock 8 4 0x0).toArray
def d2234 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x555555555555555555555564646464 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b2234_0 : List Nat := wordBlock 22 6 0xdd6d2f4e507d05fd21683744e93093367
theorem h2234_0 : d2234.checked b2234_0=true := by decide +kernel

def bad2234 : List Nat := b2234_0
theorem ok2234 : d2234.checked bad2234=true :=
  h2234_0

end Seven.GateBits.Sparsebeta1betaPlan111
