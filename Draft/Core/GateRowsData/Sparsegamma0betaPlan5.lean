module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsegamma0betaPlan5

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1162 : Array Nat := (wordBlock 8 60 0xa10b0000a10ba10ba10b0000a10ba10b00000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1162 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x9099909900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1162_0 : List Nat := wordBlock 22 60 0xa543a694f619d99367633d94d9e6525a18e2d7a38a9a86173a17e267cd505f316d710579c39b66fe599beeae6df889b7a4e6de009b6e0e6c4bc9ac28e6a5f1da8dd36834cd9f7c3651b9d9348764bfbd91c07645aad8a61f5d76497268b59a2096549a58d1c962f165611695808655f8e9573825335794926a4dcd39347ba45a1890fb0f338bacce09f2d0c18b3e6e24c4d8918b61bde986f3d212aefc48f6b0b65882cde6 ++
      wordBlock 22 36 0xe031fb59f75d4606750e25d2361747815d0b4373c739ced6773b4d9ce7167396fdc69b7711da9c46d770db0dc34156ff499be90d6f7addbde246f6e9dbd64b6eb016ba70bae7c06b9daaae1b8eb7826adcd76b72fbadc5ceb6ec5abc03eae02f6b5e21
theorem h1162_0 : d1162.checked b1162_0=true := by decide +kernel

def bad1162 : List Nat := b1162_0
theorem ok1162 : d1162.checked bad1162=true :=
  h1162_0

def codes1164 : Array Nat := (wordBlock 8 60 0xa169a169a169a10ba169a169a169a10b00000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1164 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0xbbb9bbb900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1164_0 : List Nat := wordBlock 22 60 0x79dce5e1e867808f5c685a718f09b7bd6677ca99db5664c8ed78dbe5d859975d925af69d6b90f57e38d5f697561479377e64dcd393260a4c39393084744d7a90fd5b43ec3d0c17a42e1290190a3f44ecf9d123679fcd4ba6352258ce2eb2ece48b43062c3908b08222846289a99325d5a8935ce2318bc7d8be1bde986b8f71a9d6c60fc3175bc855afa139a684ae0b0f26e838e120e07ac3098e0b74d81bbbe05dbfc13f02 ++
      wordBlock 22 40 0xc1e4d6fdaaebddc26ee281bb83e6dccb2b637d6bc03eaefdeab80bdadf6b6b5e21ad7266a6dd6a94f66a3079a6cc1a94f61a2e54685fdaa07b467633d9d0ec66ec6996625a5902a94d3c64a2b590a7963fb268e2a6a34bdd89647a17d6284fa96127ad824055f2e5d7c3b45f0355
theorem h1164_0 : d1164.checked b1164_0=true := by decide +kernel

def b1164_1 : List Nat := wordBlock 22 14 0xe2b857781eadd965b6bd26d5ad9755841d2c2cb4afeececa3739301cbeda715ee5c4f7e707c45
theorem h1164_1 : d1164.checked b1164_1=true := by decide +kernel

def bad1164 : List Nat := (b1164_0 ++ b1164_1)
theorem ok1164 : d1164.checked bad1164=true :=
  (PointBits.Chart.checked_append _ h1164_0 h1164_1)

def codes1170 : Array Nat := (wordBlock 8 60 0xa169a187a1870000a169a187a18700000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1170 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4), .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0xb990b9900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1170_0 : List Nat := wordBlock 22 18 0xe0e6375cf15c8ad1a6c3f2976fda2d841852b9605eed7e6bb5b4ec36374594d5da35d708c8dc62d7478a93c21d454c6ca93
theorem h1170_0 : d1170.checked b1170_0=true := by decide +kernel

def bad1170 : List Nat := b1170_0
theorem ok1170 : d1170.checked bad1170=true :=
  h1170_0

def codes1188 : Array Nat := (wordBlock 8 32 0xa10ba10ba10ba10b0000000000000000).toArray
def d1188 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) .zero, .directed .zero (.low 3)]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 2 32 0x99990000).toArray.map (fun i => commands[i]!)⟩

def b1188_0 : List Nat := wordBlock 20 54 0xd7d89d7cc5c9e21c9c99c04d9be019bc1a1bc0ddbbe91b6f8dadbe6ad99aa1d42a10e5a0dd59f9ed9d54a98a42925f69246e91a7a8a6258822985ca574fc174b51742166a1ff6a077688a267c6267a16611e660f9a5c57f5c4bb5bd1350b4a4c4ea4c04244ca63e9f23e92e353d234ffe344822aa032860727816260831dbf616aa614f2f145e6
theorem h1188_0 : d1188.checked b1188_0=true := by decide +kernel

def bad1188 : List Nat := b1188_0
theorem ok1188 : d1188.checked bad1188=true :=
  h1188_0

def codes1570 : Array Nat := (wordBlock 8 60 0xc1000000000000000000000000000000c100c1000000c1000000000000000000c1000000000000000000000000000000c100c1000000c100 ++
      wordBlock 8 4 0x0).toArray
def d1570 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 1 60 0x8000a2008000a2 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1570_0 : List Nat := wordBlock 22 18 0xe41a4f904a9da2c67689f3d4dbe329c1fca674f0b3a6bbafaa53e579458961744d83eeddf67167c5ac9e58d178568ddeb53
theorem h1570_0 : d1570.checked b1570_0=true := by decide +kernel

def bad1570 : List Nat := b1570_0
theorem ok1570 : d1570.checked bad1570=true :=
  h1570_0

def codes1650 : Array Nat := (wordBlock 8 32 0xc100000000000000c100000000000000c100000000000000c1000000).toArray
def d1650 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.run],[2,14,14,49,49],(wordBlock 1 32 0x8080808).toArray.map (fun i => commands[i]!)⟩

def b1650_0 : List Nat := wordBlock 20 3 0xd058ec0afeb6ce6
theorem h1650_0 : d1650.checked b1650_0=true := by decide +kernel

def bad1650 : List Nat := b1650_0
theorem ok1650 : d1650.checked bad1650=true :=
  h1650_0

end Seven.GateBits.Sparsegamma0betaPlan5
