module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan31

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1125 : Array Nat := (wordBlock 8 60 0x43004300430043c143c143c143c143c10dc10dc10dc10d0000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1125 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x3333bbbb99990000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1125_0 : List Nat := wordBlock 24 60 0xa60bb7a49927a4e73fa4ae97a4f99fa50147a544a7a58fafa5dab7a625bfa4638f7b25c07bc74c7cf1207c1ac07c30307cc6407bf22c7d1e4c7b66d47b1b088bdb3c8be5f48cc5848bef248bf8548c3a2c8c85348cd03c8d1b448d664c8ba41c8ca3107fd7c8806e9c808ec47fb7a08002a8804db08098b8809d5080e3c0812ec87f6c9880f55c7475d073096073ffe87495f882462c8327448250e481853c91001c9fc9439e31f39fb3d39ffedbad3030bb1fd7 ++
      wordBlock 24 40 0x37bea0389fb838139c385f68381e5437dc7c38bfe039135438ddbc3766940d8a740d8aa10daa9c0daac90dfe100dfe1f0c88700dc8780dc8878366d0844f908530a884a9e884f05884b4a084ffa88550d083e8f8835160a26e13a3004fa28383a31993a24023a3c13fa3cbf7a416ffa34473a21543a4d1cf
theorem h1125_0 : d1125.checked b1125_0=true := by decide +kernel

def b1125_1 : List Nat := wordBlock 23 60 0xb781bb6f12c6e05f2da49b50aac093936c67be70cea6819e717b3aefc67a900ce78919ff35b3ee5766fb9686d8470db0ca1bb6dc376ea882b6410572219a8943f58a07eb41a209c340dbb6868cad11a51a0a1eb426ff687382d0eeada2641b45f4568e40ed005edbcd9237eb886fa178de61d91132db831657088b0e0d04dc236ab85c7670e2a6e25ce5c3b57b8546c70384c8a9a9c1535562a9550552b18b46ef168e1a298e2c593638b26e5 ++
      wordBlock 23 29 0x2d33cc5ce7a8bc1531792ba2d72945b7b38b82291729d62e9eb45dd378bbb951693c649f47994d4c32e84e64ef8482d08d5eb7a0bff2618540c2f30f0b4c46b6fca86d6a86dbfd59b5297b6b7f16d9566db75d5
theorem h1125_1 : d1125.checked b1125_1=true := by decide +kernel

def bad1125 : List Nat := (b1125_0 ++ b1125_1)
theorem ok1125 : d1125.checked bad1125=true :=
  (PointBits.Chart.checked_append _ h1125_0 h1125_1)

def codes1136 : Array Nat := (wordBlock 8 32 0xa187a187a187a18700000000000000000000000000000000).toArray
def d1136 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed .zero (.low 3)]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 2 32 0x999900000000).toArray.map (fun i => commands[i]!)⟩

def b1136_0 : List Nat := wordBlock 20 24 0x3513833ed834eec45ba81638167ce56784d67da92c6995c5c15c1ed5cca58c2bbbc1e3bc36bbce23a0e58a0f1ca1478c2894921d4924e493a54a31a0
theorem h1136_0 : d1136.checked b1136_0=true := by decide +kernel

def bad1136 : List Nat := b1136_0
theorem ok1136 : d1136.checked bad1136=true :=
  h1136_0

def codes1138 : Array Nat := (wordBlock 8 60 0xa187000000000000a187000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1138 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x90009000000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1138_0 : List Nat := wordBlock 22 6 0x202e84c3ae53791e203b748a2fce62c0c
theorem h1138_0 : d1138.checked b1138_0=true := by decide +kernel

def bad1138 : List Nat := b1138_0
theorem ok1138 : d1138.checked bad1138=true :=
  h1138_0

def codes1144 : Array Nat := (wordBlock 8 60 0xa187a187a1870000a187a187a1870000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1144 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x99909990000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1144_0 : List Nat := wordBlock 22 54 0x1b31746e1cd18d93479d611df4e47ad75207804a97552a8834a4c4d2e0c94b73112f0dd4c0e7d3232d0c9210319cc0e093837b9b0e2960393b911373144e90530ad54c2e6578e345e3ef1f4e1c7e6491fa3dc8026c2074e08213d20c5448532be1621f86f4ee21db3888c3e22dc78a794e5b560976b925e04099433265b8499c3d269678b62c9ed8bebbf5d42fdb24ce47f339448
theorem h1144_0 : d1144.checked b1144_0=true := by decide +kernel

def bad1144 : List Nat := b1144_0
theorem ok1144 : d1144.checked bad1144=true :=
  h1144_0

def codes1146 : Array Nat := (wordBlock 8 60 0xa187a18700000000a187a1870000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1146 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x9900990000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1146_0 : List Nat := wordBlock 22 18 0xc3140311ac139c744f1d522dc848c73542b2012d6ed5d2e36337738d1e1e729689d10d29b06ca6d7231cbdfd8d51385738
theorem h1146_0 : d1146.checked b1146_0=true := by decide +kernel

def bad1146 : List Nat := b1146_0
theorem ok1146 : d1146.checked bad1146=true :=
  h1146_0

def codes1152 : Array Nat := (wordBlock 8 32 0xa143a143a143a14300000000000000000000000000000000).toArray
def d1152 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed .zero (.low 3)]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 2 32 0x999900000000).toArray.map (fun i => commands[i]!)⟩

def b1152_0 : List Nat := wordBlock 20 12 0x33ed834eec6784d67da95c1ed5cca5bc36bbce23a0f1ca1478924e493a54
theorem h1152_0 : d1152.checked b1152_0=true := by decide +kernel

def bad1152 : List Nat := b1152_0
theorem ok1152 : d1152.checked bad1152=true :=
  h1152_0

def codes1162 : Array Nat := (wordBlock 8 60 0xa1870000a1690000a1870000a1690000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1162 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3), .directed .zero (.low 4), .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0xb090b090000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1162_0 : List Nat := wordBlock 22 12 0x1b348477d392a5424b73113238f0dee6c7e70d2074e08535ce2230f9771b265b84
theorem h1162_0 : d1162.checked b1162_0=true := by decide +kernel

def bad1162 : List Nat := b1162_0
theorem ok1162 : d1162.checked bad1162=true :=
  h1162_0

def codes1170 : Array Nat := (wordBlock 8 60 0xa169a187a1690000a169a187a1690000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1170 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3), .directed .zero (.low 4), .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x9b909b90000000000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1170_0 : List Nat := wordBlock 22 24 0xd328058d411b34849edf92a5424c8e3c41ba6527ae5535355693d86366e1b4cb97e70d214d7391b92e5dc6ca32dc2af758b89d5f0078cc8b5133ccf0d7499f83888
theorem h1170_0 : d1170.checked b1170_0=true := by decide +kernel

def bad1170 : List Nat := b1170_0
theorem ok1170 : d1170.checked bad1170=true :=
  h1170_0

def codes1301 : Array Nat := (wordBlock 8 60 0xc143c143c143c143c143c14300000000c143c143c143c1430000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0xc143c143).toArray
def d1301 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed .zero (.low 4)]
  ⟨[.tip,.run,.mark,.mark,.run,.mark],[2,49,14,14,49,14],(wordBlock 2 60 0x9999990099990000000000000000 ++
      wordBlock 2 4 0x99).toArray.map (fun i => commands[i]!)⟩

def b1301_0 : List Nat := wordBlock 24 60 0x8cc31f8cc4458d036f8d04958d10d58d11fb8d2ba18d2cc7b6cf96b6ce70c5e7b2c5e68cc6a346c6a220808c06808cca80dc6a80dd2e80e47480e53881049c8105608114b08115749c67579c656d9d486f9d4685c7a273c7a0897464e87465ac747fb474807874b54c74b61074dd7e74de4274eae474eba882c15782c27d8311bb8312e18319c5831aeb8339ed833b13834a01834b279f7b549f7bb69f8b689f8bca9fcbb89fcc1a9fd91e9fd9809ff3ea9ff44c ++
      wordBlock 24 40 0xa35574a355d6a3e628a3e68aa31d2ea31d90a337faa3385cc00dc0c00c9a962002961db6a55298a552faa57acaa57b2ca58830a58892a61b92a61bf4a6239ca623feb3499eb34752b3ba2ab3b7de7c71967c725a7c7efc7c7fc07c99c87c9a8c7c21327c21f67c44087c44ccb5f242b5eff68cb30b8cb431
theorem h1301_0 : d1301.checked b1301_0=true := by decide +kernel

def b1301_1 : List Nat := wordBlock 24 60 0x5fd2625fd2005fdfc85fdf665fefdc5fef7a5f67325f66d0619c9c619c3a61b76861b70661ed0061ec9e6215326214d062229862223638bd8938bc0138cd9d38cc15390ded390c65391b533919cb39361f3934970e85a20e86c81047d21048f81d0adb1d0b3d1e82031e82653a13633a154d3af47b3af66500742200754800c6c700c8b100e7db00e83d84f6c184f7e784fecb84fff185472585484b8455f984571f847621847747935c17935a2da34560a345c2 ++
      wordBlock 24 40 0x3109493107c13038453036bd3f64ab3f66955b74f45b74925c15bc5c155a5c25d05c256e5b4cc25b4c605b6cea5b6c884f26234f255f4f40ef4f402b4f4e554f4d914f5e694f5da54fef1d4fee591821961822bc515b8d515ac95183bf5182fb519125519061510b29510a655125f55125315fb7965fb734
theorem h1301_1 : d1301.checked b1301_1=true := by decide +kernel

def b1301_2 : List Nat := wordBlock 23 28 0x4199ba8334fd765eaaeca4d5e3872bc6ac579221af22bb5c561ab8a615726f1ae4c5b9708932e0e165ca2ecb939997a95b2f4fa65f109cbe14f95c7032b8af58303bb05eef61013ec1fc5d8809fb0ffb7
theorem h1301_2 : d1301.checked b1301_2=true := by decide +kernel

def bad1301 : List Nat := (b1301_0 ++ (b1301_1 ++ b1301_2))
theorem ok1301 : d1301.checked bad1301=true :=
  (PointBits.Chart.checked_append _ h1301_0 (PointBits.Chart.checked_append _ h1301_1 h1301_2))

end Seven.GateBits.Sparsealpha1betaRevPlan31
