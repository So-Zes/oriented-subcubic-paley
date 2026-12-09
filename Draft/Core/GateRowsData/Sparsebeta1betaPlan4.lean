module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan4

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes284 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e100e1000000e10000000000000000000000e1000000e1000000 ++
      wordBlock 8 60 0x6547000065470fe100000fe100000000000000000000000044440000444400000000000000000000e1000000e1000000000000000000e100e100 ++
      wordBlock 8 8 0x654700006547).toArray
def d284 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .different (.low 1) (.high 2), .directed (.low 6) .zero, .directed (.low 2) (.high 2), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x208208208208208208208208208200200000000200200 ++
      wordBlock 3 60 0x2c02c640640000000012012000000008008000000208 ++
      wordBlock 3 8 0x2c02c).toArray.map (fun i => commands[i]!)⟩

def b284_0 : List Nat := wordBlock 26 60 0x757c999d5d23e7550a1dd5403b7486a49c8b06d7127695c07c516fc057dbf015a6fc055dbf01556fbdd85bb3ca56d90475b60b856cf63a5b3d515697ff25a4d3aa68e2a6d9e6d566775d0d9d2d32668ce3d98715d65fc5cd9500fc65403d994f85264f816593e04f64f5c0d9327d264c9f359320db60f963d82235f5e75e1d7560645c770116144544dcc8a93443da4c077b8c9039031572e4a782f8292809485834a211858c842bcb19348cc62d6921147d20446650110980024ed4708979c4223e49 ++
      wordBlock 26 40 0x88ac0ea227aa2879aba61b9cc786e731a1b9cc286e73061b9519866e9a6196f61864bc461815c386044ae1217c5837ec25fead4b7f1e1ddf8b33e7e2a43df89e577e24e7df87e2f7e1a2fdf85e077e0f77df8286f7de1c65f5babf7d53e3de9e1577a704bde90af579dcb71e772d979dcb59e772d379da699e44eee78a2099da57de
theorem h284_0 : d284.checked b284_0=true := by decide +kernel

def b284_1 : List Nat := wordBlock 26 60 0xacff57eb2d139ac8eca6b1a51fac09f1eaefba7aae4fa6a4e9ffa92a3b2a4a898a92a14aa4a844a5785ae91bdd9a3ada6a8e4db3a3936268e4d5fa3934d685d0c4a14ead278b0449d5352e7504059c975da7220419a1a2c6683eb296a5d8e5a8c5d969dcee5a6c83969872e5a41a3968dbae5a2c33968302e58b50b961d2ee58341a939f38645a803905350e410cf38ffae3a3d5a708e4b0ca38ab928e2588a388b6a8e202ca3875b98e1ad0a384b1a8e0abca3815828e02b2a37dfa38afef2a245241 ++
      wordBlock 26 29 0x317ae17c5db71f150dddc5266ab0a28b1c23f247086686c1f41db06ad73c19df6f05dd36c1294a6ed6f96bb10de6ebad66bac5d66ea34b3ba6ca36e9b247ba6c876e9b201b95d066e3b1e9b6c980ad089c7b2136f6c7f322b1f4beac6a305
theorem h284_1 : d284.checked b284_1=true := by decide +kernel

def bad284 : List Nat := (b284_0 ++ b284_1)
theorem ok284 : d284.checked bad284=true :=
  (PointBits.Chart.checked_append _ h284_0 h284_1)

def codes286 : Array Nat := (wordBlock 8 60 0xe1000000e1000000e100e1000000e100e100e1000000e100e1000000e100e100e1000000e100e100e100000000000000e100000000000000e100 ++
      wordBlock 8 60 0x6987000000008769000000000000876900000000000000000f870000000000000f8700000000870000000000000087000000000000000000e100 ++
      wordBlock 8 8 0x698700000000).toArray
def d286 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 3) (.low 3), .directed (.low 6) .zero, .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x8008008200208200208008208008208000008000008 ++
      wordBlock 3 60 0x2200050000050000001a00001a000400000400000008 ++
      wordBlock 3 8 0x22000).toArray.map (fun i => commands[i]!)⟩

def b286_0 : List Nat := wordBlock 26 60 0x745396dcf952673d2879cf49ca73ad039ce0b9e7374bd9c391af7051095ba67cd6e3bc75b8ee916e29055b870056e03815b72ced6d24845b48fc56d235e5b48b2d6caffadaa5b83699ddc5a37c1e689c9c5a25d016889a8da2067b685e679a16ee66813f259e0c33670d5659b498a66d13c99b411e66d0169993a0665f8c0d97e0b765f79ad97dc1f65cb339960ced65824659606cd658151595d7535621c75181f434008b90c7aa4131e7e24a9863d2a5c3348a1ddb1acae686b00ba13196602e6d71 ++
      wordBlock 26 40 0x896918e25a2db876fdaa1cbe2984886e60e259682bcac60aa7a982846660a1153827de460930818244786090e0d8242f06090a397fb6b99fed02e7fb40a5fec5767fb15c5fea54e7dc471df711c27dc46fdf711bd7c3a85dee0e5d7b83045ee09c57b81de5ec45497acb98de6516b77ea499d4f1ea753b549d4e97e753a2e9d24636
theorem h286_0 : d286.checked b286_0=true := by decide +kernel

def b286_1 : List Nat := wordBlock 26 59 0x31865d7c5ae14f168d73c57dd8710b31dbf7964efa8a8bbe9ff4ef953b6bbb2cbae857b1ba133e6e84cb3b60a4c6c9301ab00872ac00c5aaff0546b6fa35ac524beb148dbac4a41e99aea3a363ef28d8f92a3568927ba02a96b5d965ac1f596b07ca5ab73d96ab2165aac8293672724d9c99936725a4d9c9391e80fa479ba691e5f4a47970e9104dca43f213905350e3b84318ee10ae3b6ec18ed90263b59518ed652e3157cf8c55f3a3157ca8c55f262aeaf38a9734a2715b2896aa0e25a6af
theorem h286_1 : d286.checked b286_1=true := by decide +kernel

def bad286 : List Nat := (b286_0 ++ b286_1)
theorem ok286 : d286.checked bad286=true :=
  (PointBits.Chart.checked_append _ h286_0 h286_1)

def codes290 : Array Nat := (wordBlock 8 60 0x650000006500000065000000000000000000000000000000000000e100e100e100e100e100e100e100e10000000000000000000000000000000000 ++
      wordBlock 8 4 0x650000).toArray
def d290 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x202020000000004444444400000000 ++
      wordBlock 2 4 0x20).toArray.map (fun i => commands[i]!)⟩

def b290_0 : List Nat := wordBlock 24 9 0xb920deac23cda1fde195398a8c7315810e355ef8e458630b4c3899
theorem h290_0 : d290.checked b290_0=true := by decide +kernel

def bad290 : List Nat := b290_0
theorem ok290 : d290.checked bad290=true :=
  h290_0

def codes292 : Array Nat := (wordBlock 8 60 0xe10000000000e1a9000000000000e18be10000000000e1a900000000e100e18be1000000e100e100e1000000e100e18be1000000e100e100e1000000 ++
      wordBlock 8 60 0xa900000000000000a900a900a900a900a900000000000000a900a9000000000000000f0000000000a900a9000000000000000f00000000000000e18b ++
      wordBlock 8 8 0xa900a900a900a900).toArray
def d292 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 4) (.high 4), .directed (.high 4) (.low 4), .directed (.low 6) .zero]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x20000b00000a20000b00020a20020820020a200208200 ++
      wordBlock 3 60 0x60000061861860000061800002000061800002000000a ++
      wordBlock 3 8 0x618618).toArray.map (fun i => commands[i]!)⟩

def b292_0 : List Nat := wordBlock 26 60 0x80de635fe18f77985049e489e27921e59db15da76c2f29db0a0c76c00dddafff176bfe75daff7376bfd95daff5776bfcb5daff1f76bfc45dafee776be7e5da51f87693271da474076910adda3c8875393a5cb7cff726cfe5c9b0256f94499be4bef6f91d25be46716f910c5be43dd6f90485be41136f90415be40e96f90335be40bf6f90255be40796f5e5e5bd69656f59025bd627b6f57ab5b40846223e54088f90a223e188860a4a14f8b7053e28814f7e184a339a0e5530c3954990e54b9c3376b7 ++
      wordBlock 26 40 0x9aa5bca64823999205ca6481669920586605ea69816e46605b619816d6e5e4caf9792c865e4b099792c1a5a843f960699a3c19be8dc6c961b1d0f868d9c61a35ad8521096147dfa851f5ba147c72851f192147c56851f0ea147c10851ef9a147bca851eef2147185851bd06146c2785061b6140db585033ba13fda184fe11608217f
theorem h292_0 : d292.checked b292_0=true := by decide +kernel

def b292_1 : List Nat := wordBlock 26 50 0xc6979f716eda9c584a97101c65c3e963f0fa4e7c25b55701fd2ebe8e816f98a92be3fd8af8fed6bb5e3faec8fb2b744526c1f78db034adac054efaf4c55ebd30a1ad6a0f6b2d403a8d43ce8680dc9aa9e8a6aa7869aa9d726aa74e9aa9cca6aa7169aa9c226aa6fa9aa9bd66a9cd19aa730e6a9cb59aa72666a9c8b9aa71f66a9c6f9aa71a66a9c459aa5e066a97579aa5d266a973b9aa5cb66a97119aa5c0e6a96f5
theorem h292_1 : d292.checked b292_1=true := by decide +kernel

def bad292 : List Nat := (b292_0 ++ b292_1)
theorem ok292 : d292.checked bad292=true :=
  (PointBits.Chart.checked_append _ h292_0 h292_1)

def codes294 : Array Nat := (wordBlock 8 60 0xe100e100e100e100e100e100e100e100 ++
      wordBlock 8 4 0x0).toArray
def d294 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0xaaaa ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b294_0 : List Nat := wordBlock 24 6 0xc7b015bdf656b2d7d96b18496a4faf67e2c6
theorem h294_0 : d294.checked b294_0=true := by decide +kernel

def bad294 : List Nat := b294_0
theorem ok294 : d294.checked bad294=true :=
  h294_0

def codes302 : Array Nat := (wordBlock 8 60 0x47000000000000000000000047000000470000000000000000000000e1000000e10000000000000000000000e1000000e1000000000000000000 ++
      wordBlock 8 4 0x4700).toArray
def d302 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x80000080800000404000004040000 ++
      wordBlock 2 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b302_0 : List Nat := wordBlock 24 12 0x9629d3920f638e445e8d3dc288121983f7af7d625b7b552376567e7449497110f5700a5e
theorem h302_0 : d302.checked b302_0=true := by decide +kernel

def bad302 : List Nat := b302_0
theorem ok302 : d302.checked bad302=true :=
  h302_0

def codes304 : Array Nat := (wordBlock 8 60 0xcb000000cb000000cb000000cb000000cb000000cb000000cb00000000000000e187000000000000e187000000000000e187000000000000e187 ++
      wordBlock 8 4 0xcb00).toArray
def d304 : Chart :=
  let commands : Array Action := #[.directed (.high 3) (.low 3), .directed .zero (.low 5), .empty, .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0xaeaeaeaeaeaeaeaaa4aaa4aaa4aaa4 ++
      wordBlock 2 4 0xae).toArray.map (fun i => commands[i]!)⟩

def b304_0 : List Nat := wordBlock 24 36 0x939b159398039052948c50188c49fb89c41d855ec382a89b824aef7e28037e1e707c38ef7893f573e48c7372e9705ac26e01eb6dca3c689afb68959f6889086880fe685d1f685a7166d38366d08465f87d65ef7965882c6581c52e76a62e767c268bfe268bf0173cdb173c95
theorem h304_0 : d304.checked b304_0=true := by decide +kernel

def bad304 : List Nat := b304_0
theorem ok304 : d304.checked bad304=true :=
  h304_0

def codes308 : Array Nat := (wordBlock 7 60 0xca00000ca0000000000000000000ca00000ca0000000000650000065000000000000000000065000006500000000000000 ++
      wordBlock 7 4 0x0).toArray
def d308 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x88008811001100 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b308_0 : List Nat := wordBlock 24 6 0xc523a0c13767b21ba32c3fee26167519c07a
theorem h308_0 : d308.checked b308_0=true := by decide +kernel

def bad308 : List Nat := b308_0
theorem ok308 : d308.checked bad308=true :=
  h308_0

def codes310 : Array Nat := (wordBlock 8 60 0xe1ad00000000e1ade10000000000e1000000e1000000e100000000000000e100e1ad00000000e1ade10000000000e1000000e1000000e10000000000 ++
      wordBlock 8 60 0xcb000000ad00cb000f000000cb000000cb000000ad000f000000000000000000cb000000ad00cb000f000000cb000000cb000000e100 ++
      wordBlock 8 8 0xad000f000000).toArray
def d310 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 5) (.high 5), .directed (.high 5) (.low 5), .directed (.low 6) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 3 60 0x28000a20000800800800000828000a200008008008000 ++
      wordBlock 3 60 0x18010620018018010800000018010620018018008 ++
      wordBlock 3 8 0x10800).toArray.map (fun i => commands[i]!)⟩

def b310_0 : List Nat := wordBlock 26 60 0x960684a5819be90f96de4188208dc7636371d478ae4f5226b31b852079e147caa851f22e1474a0851d20614671b8501b861405ee828b52209d487826f2f2081d7e80e0ee603838f7c42d75eb8f2f76c53b1db125176c48f9db04eb76c1361daf4c47690565da40ab753447dceb2fb7383741cdf7676f97e45be55176f95365be45036f91315be3cbb6f5a471bd679f6e094edb74e356dd108db406096b3547daacfa069ac76577605556a074120c4c62183f78860fc2128fe504a3f860ce1cec338703 ++
      wordBlock 26 18 0xb5ada8698fd659eab5da64898199224ee64890199223ee647b9b981a88e6069cf981a23260688998161e25e58ec979630a5e585597961425e504b
theorem h310_0 : d310.checked b310_0=true := by decide +kernel

def bad310 : List Nat := b310_0
theorem ok310 : d310.checked bad310=true :=
  h310_0

end Seven.GateBits.Sparsebeta1betaPlan4
