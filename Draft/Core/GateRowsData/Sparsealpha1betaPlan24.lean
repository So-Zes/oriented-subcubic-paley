module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaPlan24

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1125 : Array Nat := (wordBlock 8 60 0xc10dc10dc10dc10dc143c143c143c143c100c100c100c1000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1125 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.high 1) (.low 1), .directed (.low 4) .zero]
  ⟨[.tip,.run,.run,.mark,.mark,.mark],[2,49,49,14,14,14],(wordBlock 2 60 0x7777666644440000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1125_0 : List Nat := wordBlock 23 60 0x81a8970313ee05b99c02eeb80486700722e00cbdc00ec3800816ffe54dff74db930ba72350ce3b259c60db382ba6702c6cdfb999be1c337ae166edd14a41a5945dc7289cee50e41ca1a379433ab285c9e50a3cca11cb941e3b2831be4f7c4472aee8e4ac31bb46e3714a46dfe68dba711b6a2a36cb246d7dc8daa5d1b4a02361b0c3789e86c1010d16d21a02c42e81f85c02b0b557615290c23d6383fecb86c6bf0d224e1a19bc25195038373 ++
      wordBlock 23 40 0xfa4665f40c2be671b7cc2baf9065df1119be10f97bce7ef670ddec8bfba66eb74cda9e7d97dcfb2479cca573993be704a5cc0ceb98195e1ec9ac3944d86a7fb0ba956169aec25445847dab0647360a982c0eae540013e7f4abcf6a3f9ea99f3b87de753e3ce5cbf9ca40f3877de7006fc14d43
theorem h1125_0 : d1125.checked b1125_0=true := by decide +kernel

def b1125_1 : List Nat := wordBlock 24 60 0xae807dae7ca9ae75c5ae6b0dae3f86a420b1a3f2c1a3c7e1a3b645a331d1a31c61a2f491a274b5a229ada21ef59fad039face59f16f39f16d59e59e69e59b99e4e3d9e0ede9e0eb19514d5949bdd948c8d947ec594013593f67d93ebc593e41d93e10d93d65593cb9d93c0e593767993009191df2991b449915c3d85597d854e01850e758503bd84ad398459c58442cd83c3b5838119835639834c0e834bff8301068300f7829fbb829f9d82772781739b81737d ++
      wordBlock 24 29 0xc4af3ec43adec424aac34392c32ee6c3242ec31976c30ebec30406c2f94ec2f4b6c2ee96c04ce1bf6111bee071bed5b9bbd2bdb576fab5618ab4ab52b495e2afdf25af1505aef665aec9fdaeab5daea0a5ae95edae8b35
theorem h1125_1 : d1125.checked b1125_1=true := by decide +kernel

def bad1125 : List Nat := (b1125_0 ++ b1125_1)
theorem ok1125 : d1125.checked bad1125=true :=
  (PointBits.Chart.checked_append _ h1125_0 h1125_1)

def codes1136 : Array Nat := (wordBlock 8 32 0xa187a187a187a1870000000000000000).toArray
def d1136 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2), .directed .zero (.low 3)]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 2 32 0x99990000).toArray.map (fun i => commands[i]!)⟩

def b1136_0 : List Nat := wordBlock 20 24 0xe0466df142deef6de8d6d4ed5c7f59c79fdc7939b0f3da9c65a91ada90255131b4a0434958b494032e6662e10a2e046289c220c221f6b21f3a21cb0e
theorem h1136_0 : d1136.checked b1136_0=true := by decide +kernel

def bad1136 : List Nat := b1136_0
theorem ok1136 : d1136.checked bad1136=true :=
  h1136_0

def codes1138 : Array Nat := (wordBlock 8 60 0xa187000000000000a187000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1138 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x90009000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1138_0 : List Nat := wordBlock 22 6 0xcec726f7955b72ca9b78c664c5dd58396
theorem h1138_0 : d1138.checked b1138_0=true := by decide +kernel

def bad1138 : List Nat := b1138_0
theorem ok1138 : d1138.checked bad1138=true :=
  h1138_0

def codes1144 : Array Nat := (wordBlock 8 60 0xa187a187a1870000a187a187a187000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1144 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x9990999000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1144_0 : List Nat := wordBlock 22 54 0xd343974cdd5d1816741241d045f73efcdcdfd070fcbdc3ecd704129c068770170dbf4276f8595bc8bbaf222ab9075adab02b6a5ead8642b582faa7871a98c068a965a2902642f369091f9c661e706c59c198e6eaa29b3ac26ce1d9aeef669424da4d8367801d991ef6644ad96f7b63fbbd5fa425752f95d3fa558db9561e654fab95192a38a44ce23b72f73a8bc21e20adb881b5a
theorem h1144_0 : d1144.checked b1144_0=true := by decide +kernel

def bad1144 : List Nat := b1144_0
theorem ok1144 : d1144.checked bad1144=true :=
  h1144_0

def codes1146 : Array Nat := (wordBlock 8 60 0xa187a18700000000a187a1870000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1146 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x9900990000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1146_0 : List Nat := wordBlock 22 18 0xe28d4b8a28edb34776cb95cbe2072f635ac1eea8c6559190558782f61d78d473da51c0191ff3647f9c89e3c316209835d02
theorem h1146_0 : d1146.checked b1146_0=true := by decide +kernel

def bad1146 : List Nat := b1146_0
theorem ok1146 : d1146.checked bad1146=true :=
  h1146_0

def codes1152 : Array Nat := (wordBlock 8 32 0xa143a143a143a1430000000000000000).toArray
def d1152 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed .zero (.low 3)]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 2 32 0x99990000).toArray.map (fun i => commands[i]!)⟩

def b1152_0 : List Nat := wordBlock 20 12 0xdf142deef6c79fdc7939a91ada90254958b494032e10a2e0461f6b21f3a2
theorem h1152_0 : d1152.checked b1152_0=true := by decide +kernel

def bad1152 : List Nat := b1152_0
theorem ok1152 : d1152.checked bad1152=true :=
  h1152_0

def codes1162 : Array Nat := (wordBlock 8 60 0xa1690000a1870000a1690000a187000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1162 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4), .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0xb090b09000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1162_0 : List Nat := wordBlock 22 12 0xd32e274117dc433470170dbc60dada97a701699b3ac2692cdd9912b572819561e6
theorem h1162_0 : d1162.checked b1162_0=true := by decide +kernel

def bad1162 : List Nat := b1162_0
theorem ok1162 : d1162.checked bad1162=true :=
  h1162_0

def codes1170 : Array Nat := (wordBlock 8 60 0xa169a187a1690000a169a187a169000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1170 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3), .directed .zero (.low 4), .directed (.high 3) (.low 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x9b909b9000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1170_0 : List Nat := wordBlock 22 24 0xe1674b634c1d32e271cad9c43346f1836a853a680d359ad5263fd728af8ba041fd701699a4b375d2a1d5ca064b59a90af1a36338cbb5de25bff87e2b21706ac3771a
theorem h1170_0 : d1170.checked b1170_0=true := by decide +kernel

def bad1170 : List Nat := b1170_0
theorem ok1170 : d1170.checked bad1170=true :=
  h1170_0

def codes1301 : Array Nat := (wordBlock 8 60 0xa143a143a143a14300000000a143a143a143a143a143a14300000000a143a143 ++
      wordBlock 8 4 0x0).toArray
def d1301 : Chart :=
  let commands : Array Action := #[.directed (.high 1) (.low 1), .directed .zero (.high 4), .empty]
  ⟨[.tip,.run,.mark,.mark,.run,.mark],[2,49,14,14,49,14],(wordBlock 2 60 0xaaaaaaaaaaaaaa4444aa444444aa44 ++
      wordBlock 2 4 0xaa).toArray.map (fun i => commands[i]!)⟩

def b1301_0 : List Nat := wordBlock 23 60 0x4fbc029f775d3d839a7b0494f461a9e8b8d3c420a7881745a2808b44210043a20083c3e99c07d32a0dc44a1b88783670606ce050d8eb21b1d48361ffc6c3f88d7ff51affce309a6661345cbb60d976bff24000e47ffac681ed0d03be19d21c33a3c8659bb0cb35a191688322ca063eef0c7dc215eec62bdce45537f8aa6d5153dea2a7b2c53f668a7ea314dd7229ba3c36dd906dba40d973c1b2e40345a7068b400cfbd019f7683318e06630e ++
      wordBlock 23 40 0x9dafd13b5f6a72cfb4e59e89c1325382612700c44e017a957b292af5721c112438216813c6d0278a203b024075f680abb9015739fea9e3fd52e7f9a64ff3491f7b943ef71a7d0d38fa1a39c20d23841887042f8e08581c0cb93819566ef154dde239bb44b37687a5fd8e4bfb1914006ba800ad
theorem h1301_0 : d1301.checked b1301_0=true := by decide +kernel

def b1301_1 : List Nat := wordBlock 24 60 0x926dbc926d68926056926002925042924fee91bf8e91bf3a8454328453de8439668439128403ce84037a83db9c83db4883ce3683cde27bf7557bf72b7be7417be7177ba6f17ba6c77b998b7b99617b7ebf7b7e9572e3c872e39e71219871216e70ad8b70ad7d6f36636f36556c43f76c43b16b62df6b629966497066494665f6cb65f68565d56365d55560fa6160fa3760df9560df6b60a9fd60a9d36081cb6081a160746560743b5ed2415ed2254efabe4efab0 ++
      wordBlock 24 40 0xb4e8d5b4e8abb4a07bb4a051b2dbc7b2db81af69caaf6976aec902aec8aeaeb8eeaeb89aae789eae784aae6b38ae6ae4a319a7a31961a2fedba2fe95a2f175a2f12fa2e161a2e11ba250ada250679c924c9c92229494ed9494a7946cbb946c75945f55945f0f93cbf393cbad93c3e993c3a3928888928834
theorem h1301_1 : d1301.checked b1301_1=true := by decide +kernel

def b1301_2 : List Nat := wordBlock 24 28 0xc523f1c523e3c37599c3756fc32535c3250bc31d2bc31d01c2fd03c2fcd9c2ecefc2ecc5bf5a21bf59dbbf4a0dbf49c7bf09bdbf0977befc57befc11bee18bbee145b591a7b5917db5717fb57155b4f0dfb4f0b5
theorem h1301_2 : d1301.checked b1301_2=true := by decide +kernel

def bad1301 : List Nat := (b1301_0 ++ (b1301_1 ++ b1301_2))
theorem ok1301 : d1301.checked bad1301=true :=
  (PointBits.Chart.checked_append _ h1301_0 (PointBits.Chart.checked_append _ h1301_1 h1301_2))

end Seven.GateBits.Sparsealpha1betaPlan24
