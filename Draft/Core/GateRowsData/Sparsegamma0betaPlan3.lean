module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsegamma0betaPlan3

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes850 : Array Nat := (wordBlock 8 60 0xc100c10d000000000000c10000000000000000000000c100c10d000000000000000000000000000000000000c100000000000000 ++
      wordBlock 8 60 0xd00000000000000000000000d000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d850 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x46000400000460000000004000 ++
      wordBlock 2 60 0x80000080000000000000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b850_0 : List Nat := wordBlock 24 30 0xe12b1bd86d1fd3ac1ed00184c6ebd2c233fbbe5703b95517b57ee7ac35a9a651e5a38a44a0019e9abe8d94a4f993eb7191e8178ef6358906d4861fbf836abb8050a97ca7b87b2a606ec54865f0745446c5038a7302f45601c81c
theorem h850_0 : d850.checked b850_0=true := by decide +kernel

def bad850 : List Nat := b850_0
theorem ok850 : d850.checked bad850=true :=
  h850_0

def codes852 : Array Nat := (wordBlock 8 60 0xc100c100 ++
      wordBlock 8 4 0x0).toArray
def d852 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 1 60 0xa ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b852_0 : List Nat := wordBlock 22 3 0x2d316f94769a0eb5b
theorem h852_0 : d852.checked b852_0=true := by decide +kernel

def bad852 : List Nat := b852_0
theorem ok852 : d852.checked bad852=true :=
  h852_0

def codes858 : Array Nat := (wordBlock 8 60 0xc1000000c10000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d858 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 1 60 0x8800 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b858_0 : List Nat := wordBlock 22 3 0x385adbdce35f2e73c
theorem h858_0 : d858.checked b858_0=true := by decide +kernel

def bad858 : List Nat := b858_0
theorem ok858 : d858.checked bad858=true :=
  h858_0

def codes874 : Array Nat := (wordBlock 8 60 0xc100000000000000c100000000000000 ++
      wordBlock 8 4 0x0).toArray
def d874 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 1 60 0x8080 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b874_0 : List Nat := wordBlock 22 3 0x350867c253fee6b90
theorem h874_0 : d874.checked b874_0=true := by decide +kernel

def bad874 : List Nat := b874_0
theorem ok874 : d874.checked bad874=true :=
  h874_0

def codes948 : Array Nat := (wordBlock 8 32 0xc1000000c1000000c1000000c100).toArray
def d948 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.mark,.run,.run,.mark],[2,14,49,49,14],(wordBlock 1 32 0x2222).toArray.map (fun i => commands[i]!)⟩

def b948_0 : List Nat := wordBlock 20 3 0xa66de9f2df90d8f
theorem h948_0 : d948.checked b948_0=true := by decide +kernel

def bad948 : List Nat := b948_0
theorem ok948 : d948.checked bad948=true :=
  h948_0

def codes1058 : Array Nat := (wordBlock 8 60 0xa10ba10b0000000000000000a143a14300000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1058 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 1) (.low 1), .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 2 60 0xbb00009900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1058_0 : List Nat := wordBlock 22 30 0xe10b6b7bb56dc5aeb680aad7aa6b41f1dcbcbf725cedc7a5471c6ddaf4aa6aa689a98066a1079a5e9a53d5774aa55d262e7484d1d17d37308168b8a4a2d9c48af43a24c8287fd6e1f03c86d14e18ecf85a52e
theorem h1058_0 : d1058.checked b1058_0=true := by decide +kernel

def bad1058 : List Nat := b1058_0
theorem ok1058 : d1058.checked bad1058=true :=
  h1058_0

def codes1066 : Array Nat := (wordBlock 8 60 0xa10b0000a10b0000a10b00000000a10ba10b0000a10b00000000000000000000a1000000000000000000000000000000a1000000a1000000 ++
      wordBlock 8 60 0xa10b0000 ++
      wordBlock 8 8 0x0).toArray
def d1066 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x6060600660600000400000004040 ++
      wordBlock 2 60 0x60 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1066_0 : List Nat := wordBlock 24 60 0x5f35835f02fb5cd8ab57c84e57c60257354e50b4e650b04e509956507ab64f898a4b4b1e47491e4746d24715d247068246b61e42617e412dc64129f241254a40aec740a71f40987a4037574018b740172f4014e340110f3f842f3f600a3f5b723f0a5a3ed5863ed4c23ed1b23ed0ee3e76863e36363e33ea3e319e3e2f523d2a673d22bf3c71ba3c6d223be0523b51263b4d523aa96a3a33ab39a607399e5f398ef6398b2239836a397ed2334c9b2cdb4a1bd93e ++
      wordBlock 24 40 0xcc3881cc33e9cb43a9ca7ae9ca71b9c9e59dc9854dc97c1dc94375c910edc8b8b9c8af89c6f689c6ed59c6e69dc52d75c43255c1a446c1a072c14341c13ea9bfde42bc8762bb1a71bb15d9b9054eb8fda6b82789a526619da5958e5df671b34671aeae7087ea69754f67b19767adc36135b75f71ff5f6e2b
theorem h1066_0 : d1066.checked b1066_0=true := by decide +kernel

def b1066_1 : List Nat := wordBlock 24 47 0xe5c55ae42ed9e42731e40271e398c9e39741e394f5e39121e30441e24346e23b9ee1bf96e1b046e14089e138e1e125b2e0aa79e0a2d1ddb919dd85c2dd4882dd4572dd40dadd3e8edcf11ddc1a16da5a32da503eda0209d9fd71d99615d97cd1d89802d88e0ed867a9d76be2d761eed5a392d38341d28193d27f47d1c4e5d1bbb5cefae7cc71edcc3d19cc3c55
theorem h1066_1 : d1066.checked b1066_1=true := by decide +kernel

def bad1066 : List Nat := (b1066_0 ++ b1066_1)
theorem ok1066 : d1066.checked bad1066=true :=
  (PointBits.Chart.checked_append _ h1066_0 h1066_1)

def codes1082 : Array Nat := (wordBlock 8 60 0xa10ba10ba10ba10ba10ba10ba10ba10b00000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1082 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4)]
  ⟨[.tip,.run,.mark,.mark,.mark,.mark],[2,49,14,14,14,14],(wordBlock 2 60 0x9999999900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1082_0 : List Nat := wordBlock 22 60 0xa933d6a43c5a8e43592f2b542459459274bb2dd2bc7b4a9c2d286e349fffd27c2b499aed2539749483d2514b493f0d2469348ef6ccbd4e2e6f98b912e2e19d8b759e2dc418b664e2d7da8b5ea62d6e58b5ad22d4378b30b62953e899ec2208ed88038e1fe3587f06a1fb8787e7fe1f93b87e3661f81587cdf61f0cf87b8861e21284fa720a36bc2847f0526e81452202a9a80a2c200c35c02d03006d38016b600421800e3a ++
      wordBlock 22 40 0xdecbab7aa61de0abb743f1dceb07546cdd5083750a46d40a7b475bed1b85b440cdc98f4725919c92107243a9c88e0720359c7b7a71e705c799071e331c789b71d879b1936ac5659b0db36c2cd9ac2186b03c9aba7a6ac839ab1196ab9adaa90f6a8415a98fb6a549da94326a4e7d
theorem h1082_0 : d1082.checked b1082_0=true := by decide +kernel

def b1082_1 : List Nat := wordBlock 22 14 0xe43d1b906e5e3f6d783e42e0eccb8338ae0786b7fdf2df92bb7e262df805b7ddcadf216b7bda2
theorem h1082_1 : d1082.checked b1082_1=true := by decide +kernel

def bad1082 : List Nat := (b1082_0 ++ b1082_1)
theorem ok1082 : d1082.checked bad1082=true :=
  (PointBits.Chart.checked_append _ h1082_0 h1082_1)

def codes1084 : Array Nat := (wordBlock 8 60 0xa10ba10ba10ba10ba10b0000000000000000a10ba10ba10ba10b0000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xb000000000000000000000000000000000000000000000000000000000000000000000000a10b0000 ++
      wordBlock 8 8 0x0).toArray
def d1084 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 5) .zero, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x99999000099990000000000000000 ++
      wordBlock 2 60 0x100000000000000000090 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1084_0 : List Nat := wordBlock 23 60 0x7ef90efbca79f33fd38878c6e8f4edb3709b624933c28366544ecc963d990ddb320f765f86ec780ad85b792fb8d25f6254bc729d66b592cd2de59a124b33c295f50f2a4d72535954a205393c1f927801e4dbbce966da92508720614d3f824c75e75ceb7f19bcab23790cc6f1868de1e71b230633c2ec669a08bc62316e8872cece657e908afad51253971fc6e43d57786d4f10d10171a10de2d7da83564f058bea09a71e0f29f8194e301e84f ++
      wordBlock 23 40 0xb85bdf6304cac5eaf579caaadc22d5b7b2ab6d1956d722abb67d575daa8a145508c52a1140d421eea842b74fe6479d8fad34169a5a1bb49c55a91930d217f3a39bc14733ae8e62c51cbf6a2b8bf42832e82490d048f0a09059411fee81358d025bca04a5340931e800fbefe0dadfc08fbf7ed3
theorem h1084_0 : d1084.checked b1084_0=true := by decide +kernel

def b1084_1 : List Nat := wordBlock 24 60 0x9d0a299bee1d9ac11198a30198056698019294618592399e90ebd98fa95d8f49c68e0fde8e0e568e08368e06ae8d21c28c2be18b85168aed7e8a03fa8787c987833185d8b280f6798084657f48cd7f41257c61897731e6772d4e771e097716617713ed770abd715bfe702b46702a827022167021526f8a976f82ef6dd9266dd6da6901b369002b68fa0b68f883680b0268066a674e0f6462cf645e3761f432608d475fb24f5f20d75f1c3f5f186b5f17a75cc3ff ++
      wordBlock 24 40 0xc9265dc92599c6d74dc6413dc3d055c3cf91c3cc81c3cbbdc376dec0e69dbd6921bd6179bc332abc30debc2e92bc2c46b9f439b8d44eb7183eb70f0eaad83ea908eda853a1a74909a70e15a56dbda4cccda4ca81a4c5e9a4c2d9a42521a15599a0d40da035ae9e799e9dd0759d38dd9d38199d2fad9d2ee9
theorem h1084_1 : d1084.checked b1084_1=true := by decide +kernel

def b1084_2 : List Nat := wordBlock 24 49 0xe46f1ee387f1e30eeee3037de30131e2fee5e2fc99e1e2cee1e146e1db26e1d99ee1c34de1ba1de14cbee0209edd2c2edc1952dc188edc157edc14badbe461da8fadd99889d990e1d98e6dd98c21d98789d98479d86001d607c1d30fa5d30e1dd30bd1d307fdd2114dd15c01ce761dce6c29cc09cdca9b39c9e415c9e28dc9e041c9dc6dc9c59dc942a6c93e0ec92f8dc92ec9
theorem h1084_2 : d1084.checked b1084_2=true := by decide +kernel

def bad1084 : List Nat := (b1084_0 ++ (b1084_1 ++ b1084_2))
theorem ok1084 : d1084.checked bad1084=true :=
  (PointBits.Chart.checked_append _ h1084_0 (PointBits.Chart.checked_append _ h1084_1 h1084_2))

end Seven.GateBits.Sparsegamma0betaPlan3
