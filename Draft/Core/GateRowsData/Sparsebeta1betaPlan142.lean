module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan142

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2704 : Array Nat := (wordBlock 8 60 0xc1e3000000000000c1000000c100c1000000c100c100c100c100c100c100c100c1e3000000000000c1000000c100c1000000c100c100c100c100c100 ++
      wordBlock 8 60 0xd0000c100c100c100c100c1000000c100c100c1000000c10d000000000000000d0000c100c100c100c100c1000000c100c100c100c100 ++
      wordBlock 8 8 0xc1000000c10d0000).toArray
def d2704 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x600040440444444460004044044444 ++
      wordBlock 2 60 0x3044444044407000304444404444 ++
      wordBlock 2 8 0x4070).toArray.map (fun i => commands[i]!)⟩

def b2704_0 : List Nat := wordBlock 26 60 0x8c125022a1ee487510921cc38186c1b3e1b06cc8391bce0e46f0835976e0d65d57fa78bdfe5b2f7dbd1f5eab28e797fe45e5ff8c77ebe99df6ca6742ff35d0bfc87413d05d04f3e72def05cb7bbb7026419c080e76c7f025b1fc036c501d5b140706888c91a1d294686a9f5a1a5206868959a19d24607327581cb77604e0b181376858c22f563085b5836cc160d9a852872cd4a1b8d4b5883d2d61ad496088d25803942ac3290aaee03c66ea8f19b4835cec70d739f63539fccd4e791344da84d134b7 ++
      wordBlock 26 40 0xa9150b6a398c5a8e62ee9d2611a74023a98e341a5d9b669255f4a4957aa91a7bca3e9f328df885a1dcc168691d2a1a473680826e9f26b127c2a349ea56b273bfd69cdbd6673676b9bcc8de6f09fc9bbf2926d77e99b35d466cc713991fe5a646f85981b40e60523c9796a365e4d2d96c84da5aa093935b62e43337a8f14b223c3aa9
theorem h2704_0 : d2704.checked b2704_0=true := by decide +kernel

def b2704_1 : List Nat := wordBlock 26 60 0xc5eb9af170afac438be710e297c4357eb10cdf0c4029330b89e1c28cbef09ed3bc25f2a7053a31c047f06fef234bfa6726fac253bea88aefa4f23bc2d806ef89e6bbc39beedfc73bb7eebeedf7e5bb79f46ed79e7bb26e46eab666baad96ae9e556ba24432e2313fb785b62dc9fa6b727e82d6982bb49cb66d0c0e1b41d76ecd84d7b264a9ec92a1fb1d74bec1be3eb068dcac0d7d0aec377eb9df1eae6f0fab69fdeada7ae2b6983cada2b5ab59c4eacb63feb14c6baaa9096aaa418aa93962a6618e ++
      wordBlock 26 5 0x3242881c886d2719531ec64762f17be7f
theorem h2704_1 : d2704.checked b2704_1=true := by decide +kernel

def bad2704 : List Nat := (b2704_0 ++ b2704_1)
theorem ok2704 : d2704.checked bad2704=true :=
  (PointBits.Chart.checked_append _ h2704_0 h2704_1)

def codes2706 : Array Nat := (wordBlock 8 60 0xc1000000c10000000000000000000000c1000000c1000000c1000000c1000000c1000000c1000000c1000000c1000000c1000000c1000000 ++
      wordBlock 8 4 0x0).toArray
def d2706 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x88008888888888 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2706_0 : List Nat := wordBlock 24 21 0xc5e12fc5e12cc5e129c5e126c19921c19920c1991cc1991bb91bc2b1ed89b1ed87b1ed84b1ed7fac0e4ca1f9d09d56ae9ca0599b3c139a1ab3990408986b23
theorem h2706_0 : d2706.checked b2706_0=true := by decide +kernel

def bad2706 : List Nat := b2706_0
theorem ok2706 : d2706.checked bad2706=true :=
  h2706_0

def codes2710 : Array Nat := (wordBlock 8 60 0xc1000000c1000000c100c100c1000000c100c100c1000000c100c10000000000c1000000c1000000c100c100c1000000c100c100c1000000 ++
      wordBlock 8 60 0xc1000000c10dc100c100000000000000c1000000c100c100c100000000000000c1000000c10dc100c100000000000000c1000000c100c100c100c100 ++
      wordBlock 8 8 0xc100000000000000).toArray
def d2710 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x4040444044404400404044404440 ++
      wordBlock 2 60 0x406440004044400040644000404444 ++
      wordBlock 2 8 0x4000).toArray.map (fun i => commands[i]!)⟩

def b2710_0 : List Nat := wordBlock 26 60 0x8ee52aa3b745e8edb1c23b416e8ec85c23af9368eb39423a8b548c781d230669e899ff42266fbc8745af61ca62887278061c32ee870c1261bca4f7fa57e9fe7b2a7f8a0d1fe081a7f79fddfdd7b97f6d379fd94e07f50701fd1c247f4101df828d17dd0975f0b7897c2a88ddfcfb277c6661df144777a9979de60bd7795771c12c5a70137fdc04b296fe69d5bf77776fdc8d1a266126890c89a21aee687f675a1d80b686b4f1a1677f684e759a11729683c6a1a0c94c682afb182bb1c58f2fed25f005 ++
      wordBlock 26 40 0xa0193b27341ef9c96dee71cac79bdb40e6df32d9b6ab4e6d82be9af22626b9b0a99f847667d3b799890fa6609729911cae639bab986446e61810797fc7865fc453977f3525d99ae96b380a5aa34d969ec325a5af2968eafe5a2d679681eda59e7b8966f366599498965e7764ebc73934093640e07890361ba3c457a8f01eea3bb4c4
theorem h2710_0 : d2710.checked b2710_0=true := by decide +kernel

def b2710_1 : List Nat := wordBlock 26 60 0xbec4b4ef958adbd153f6f409f5bcf91c6f39969bcce3c6ea409eba59e32e95a2ab9f2b12e7cabeb9f0b36e74f93b9ba68adf85c4b7ac84addf154b742b82d2de3db2e942ecb5215b2cc7eecadebfb2afb06ca6ba1b23d17ac820acb05f712c003eead4245ab47306ad09ffab3c4d8ace47bab065f9ac197beb05899abfd586afa50fab10dcaabd038aabb15ea982cbaa5ca06a4c4b9a8d2b8e97190ca49c2b290be7aa42da1a8d854ca36151e8d750aa3326ca8ca158a2daa928ab71aa20ba66867473 ++
      wordBlock 26 23 0x31db5ccc758b5b1d42bcc73be031ccf82c71f18b18fac0c611cdb176371c59f3f70cd642c32c2fb0c483cc306abb0bf52ac1c919b06d170c1ac55b065e1ac18f87305eafcbf950cefde0f9
theorem h2710_1 : d2710.checked b2710_1=true := by decide +kernel

def bad2710 : List Nat := (b2710_0 ++ b2710_1)
theorem ok2710 : d2710.checked bad2710=true :=
  (PointBits.Chart.checked_append _ h2710_0 h2710_1)

def codes2712 : Array Nat := (wordBlock 8 60 0xe300c1c100c100c100c100c100c100c100c1c1c1000000c1e3c100c1e300e300e300c1c100c100c100c100c100c100c100c1c1c1000000c1e3c100 ++
      wordBlock 8 60 0xc100c10000cbc100c1000000c100c100c100c100c100c100c1000000c10d0000c100c10000cbc100c1000000c100c100c100c100c100c100c1e300e3 ++
      wordBlock 8 8 0xc1000000c10d0000).toArray
def d2712 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 5) (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 3 60 0x81208208208209200288282081208208208209200288 ++
      wordBlock 3 60 0x2080c82002082082082003002080c8200208208208282 ++
      wordBlock 3 8 0x200300).toArray.map (fun i => commands[i]!)⟩

def b2712_0 : List Nat := wordBlock 25 60 0xdba14bedcf4ef6e751bb737dfda3a4b6cab37f63ed9fb1f6c3d8c1c4ec5423762a107b145cbd8a03aec501bf626b6f9badb8cdc16c66d805b35e4499ac744cbf08565dccb32e85a196fff2cb490a657640f2b0687953dbfca895be51876f0ec06d824b10c09c475da00d2ecfee16d2b44b1f90ed836fd2b38f8359c639a112de4de96be5ac72f2639f6902a44481509a19a4d8f229ea6380f531c0001756518a605e353025ea6f0ebce970de726abf39352e97797d476c85c1e3ec6 ++
      wordBlock 25 40 0xee6f5d770ccebb57dcfdabee2ed4f61f690e9fab6119d12da6e85a78742d39ba0b951d05ca2e82cfa7413d07a09e79d04c8ee7f09a73aaa1f9c0e23ce0463e700daf37f1679bf357cdf6fde6fa27f37b11793be31c81fb3e3093e71793bb872931be333bdf199aef67f6f7abf17b81649dba955edd2a876e8fe7b74545
theorem h2712_0 : d2712.checked b2712_0=true := by decide +kernel

def b2712_1 : List Nat := wordBlock 26 60 0x9af21ee6a41619a7e44e69cb5a9953786654ddc9832bf260caf697c0d265f033f968cad6581d5a9445d32439930906507e4194158ed912a38a3b98dd32c62afd6689b808226e01a880347e1e4ae3866d4c2183b6985f610e13f8b484fa27e13e89c84ea1420f22ac839115a0e4450836431a0d80a983602920d7b48835976e0d65d883581f20a2f308275b0a09d166827257209c6ae827054a09bbf6826e52209b69a823603e0407857f76a45f94ce07c62d19f18b417ada3bde69aff7934ddde04da8 ++
      wordBlock 26 40 0x9cbbada7268d99c9a35a725b709c8ed2e723b489c896f2721db29c856a2720d9e9c2c4fe7083db9c15936703b739c037266feaf89bf815e6f8ff39bd53fe6f4cf59b99a526e668f9b80dba6e03699b7cd566deb3d9b7775e6dd5cd9b741c66d1a499b3f33e6cef699b1f02e6c7c059b1453e6c413b9b0cf566c31279af422e6bd085
theorem h2712_1 : d2712.checked b2712_1=true := by decide +kernel

def b2712_2 : List Nat := wordBlock 26 60 0xa84f6ae9f8ba0a77869a9d2e1ca6f66fe99cc7aa65650297bf4fa5efd1693446ea4ba54a9184c6a455d8a9139dea44bc9a9129d4a44a72a911f12a443bea90e150a42cf7a8f29fca3b3b828d77e6a35df868cd6f3a325a8e8b6aaea2c1df28ad9eea28ef4688541da1bd4628699fca12533a8335cea04a25a8128919ffe6e67e3f939f42d427c379e9ec03927a4d5a9db63aa76ab869d9f7e276631e9d8e13e7635749d8200a74cbb19d279367476139d1c2fe7455e59d0a0ee73fac99ce1dd272feca ++
      wordBlock 26 40 0xb013c62c04f0eafffad2bffeaaaed2c0ebb49ddaeba16ebae858aeb2106ba9ab6ae8079eba01e4ad9f5c2b52e6fac177beb05de5abff60eafa267ab76066ad87b5ab10dfeac15d2aada94aaa2369aa7d816a9c877aa6b676a97ff3aa57f6aa95d2caa54a06a95274aa53f1aa8df29a9c73e6a5a335a954b46a395fca8d1662a2b781
theorem h2712_2 : d2712.checked b2712_2=true := by decide +kernel

def b2712_3 : List Nat := wordBlock 26 60 0xbd3acb2f09301bc14826f05145bc07fc6f01fecbbfbe42efacb7bbeb2caedea7fba6f4c2e98fccba588fae94764ba486e2e91c5cba466eae919aeba4514ae8ec48b9eeac2e7baaab9d28f2e6f9d8b9898d2e4af0cb8c0876e2c1cdb83d392e0b494b7e1742df3da1b7b69eedcda72b72688adb6b60b675b92d8f070b5d4392d67d32b51caa2d33680b4cd9ead1316fb42f8d6ccc6a2b318e06cc637cb2c46cecb019ab2a850eca73b5b22707ec84103b2103f6c67c17b1246fac42e98b0a1216c2215f ++
      wordBlock 26 40 0xc73b3631c4158c6a930b1a7734c621def188776c60dc5f164c9cc59325b160c4cc58311b10c5e6c34855b0b3ed9c2cfb4f0aebe3c2b587f0ad5bdc2a8e3f0a788dc29e21f069125c1a24570638c5c17567f03c309c0903f301957cc00cf0eff8849bfe210efdadf9bf5b6a6fd6da6bf06546fb6dd1be76596f9d959be5f926f97e3d
theorem h2712_3 : d2712.checked b2712_3=true := by decide +kernel

def b2712_4 : List Nat := wordBlock 26 8 0xc89994720cc70c8331b7209edfc7afcd31e91a6c748a6b1d1531
theorem h2712_4 : d2712.checked b2712_4=true := by decide +kernel

def bad2712 : List Nat := ((b2712_0 ++ b2712_1) ++ (b2712_2 ++ (b2712_3 ++ b2712_4)))
theorem ok2712 : d2712.checked bad2712=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h2712_0 h2712_1) (PointBits.Chart.checked_append _ h2712_2 (PointBits.Chart.checked_append _ h2712_3 h2712_4)))

def codes2718 : Array Nat := (wordBlock 8 60 0xc100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c100c1000000c1000000c100c100c100c100c1000000c1000000 ++
      wordBlock 8 4 0xc100c100).toArray
def d2718 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0xaaaaaaaaa88aa88 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b2718_0 : List Nat := wordBlock 24 39 0xc7e8dac77dc6c74ae0c6e23ec52d7bc52d75c138b6c138b1beaaadbe8d5dbe321fbc8025ba6ac4b33f4eb32f43b2f18ab2208db2208aaed71aa92813a3912a9da4719d945d9c35439c151b9a4ac89a2ffc935a45932cb78f7aaf8ecf2f86aa7584bffc7ff4dc7f91b679bd1c784def728ed96f352c
theorem h2718_0 : d2718.checked b2718_0=true := by decide +kernel

def bad2718 : List Nat := b2718_0
theorem ok2718 : d2718.checked bad2718=true :=
  h2718_0

def codes2728 : Array Nat := (wordBlock 8 60 0xc100c100c1000000c100c100c1000000c100c100c1000000c100c100c100c100c1000000c100c100c1000000c100c100c1000000c100c100c1000000 ++
      wordBlock 8 4 0xc1000000).toArray
def d2728 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0xa8a8a8aa8a8a8a8 ++
      wordBlock 1 4 0x8).toArray.map (fun i => commands[i]!)⟩

def b2728_0 : List Nat := wordBlock 24 33 0xc69018c626d2c42c37c42c32c2f888c0667abfa6b0bcce75bbb1d5bbb1d2b4838cb21055b07967adbdc1adbdbbace396a773219f61369ceb8f9ba7269b46cd937241909c408c81cc89d67386a270867cec7e0a697c5d9479776f7964ad72e1c17296b9
theorem h2728_0 : d2728.checked b2728_0=true := by decide +kernel

def bad2728 : List Nat := b2728_0
theorem ok2728 : d2728.checked bad2728=true :=
  h2728_0

def codes2730 : Array Nat := (wordBlock 8 60 0xc1000000c100c100c1000000c100c100c1000000c100c100c1000000c100000000000000c100000000000000c100000000000000c100000000000000 ++
      wordBlock 8 4 0xc100c100).toArray
def d2730 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x8a8a8a880808080 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b2730_0 : List Nat := wordBlock 24 60 0xc0d58cc0523dbfcc45bfb975bf4b9fbf2e1dbefddbbeaad5be8535bda433bc37d6ba2290b9ea20b9214bb90e7bb89dfcb88b2cb8053bb7975eb7848eb36776b2c697b25b7fb235dfb1e03bb15a3ab14200b131f1b0d6ebb063cab02b5aaec9bcae1e1dac33dbac0e3babc605ab8d95ab4ac6a9b8c9a98059a9357aa8fd0aa50592a4dff2a3fef4a3d954a39685a383b5a2e026a1f1b8a1cc189cb87b9cb8789bcf749bcf6f9b64559b644f8644ad777d0071a2e6 ++
      wordBlock 24 15 0xc8c747c8515dc80125c7ce0ec79dfcc78086c6c770c671dfc6396fc5f3f0c5e120c5709fc2ad0bc1c401c150d3
theorem h2730_0 : d2730.checked b2730_0=true := by decide +kernel

def bad2730 : List Nat := b2730_0
theorem ok2730 : d2730.checked bad2730=true :=
  h2730_0

def codes2736 : Array Nat := (wordBlock 8 60 0xc1000000c100c100c1000000c100c100c1000000c100c100c1000000c1000000c1000000c1000000c1000000c1000000c1000000c1000000c1000000 ++
      wordBlock 8 4 0xc100c100).toArray
def d2736 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x8a8a8a888888888 ++
      wordBlock 1 4 0xa).toArray.map (fun i => commands[i]!)⟩

def b2736_0 : List Nat := wordBlock 24 24 0xc846a7c846a2c532cec36618c2a514c27f90c04f93c04f90bdbf0abd2647bc3a4fbbef47b9214ab3621bb36215aecf1eaebc5cae4109ad223eab8d91a505909539fe8f7acd807804
theorem h2736_0 : d2736.checked b2736_0=true := by decide +kernel

def bad2736 : List Nat := b2736_0
theorem ok2736 : d2736.checked bad2736=true :=
  h2736_0

def codes2756 : Array Nat := (wordBlock 8 60 0x8109000081000000810000008109000081090000810000008100000081e3000081e30000810000008100000081e3000081e300008100000081000000 ++
      wordBlock 8 4 0x81090000).toArray
def d2756 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 3), .directed (.low 1) (.low 5), .directed (.low 3) .zero]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0x704040707040406060404060604040 ++
      wordBlock 2 4 0x70).toArray.map (fun i => commands[i]!)⟩

def b2756_0 : List Nat := wordBlock 23 60 0xa046d34085fe755bdcea9f39b49bf368d5e6aa504d543e9aa7c3354c7660479cc082f980e13301a9e55b484ab50891e8b723cb4e454ac48a7d08eae971d5ba63735fc6e65d8dc3e91b864a36f02c6dda38bb6b1176bda26a5e44d45a891dd3123586166bec2cb93858f090b1c8a140a14280e07f6294fec091fc6b43f8ca47d0fd0fa1981eade73d5a46794a1af28e15e501d3c9eb2793aecf27141dcb6d3b95b4752548ea4909d481f3a8f18 ++
      wordBlock 23 40 0xbcec0b79d68eeeffc5ddf96b96e0772d8fee47eadc8eafb91ca77237c6d2f60da5dfdb3465f6689aec2926d851ebb0a313614316c1605d82b47ae4adf5c92aead58d55aab8aa2dd754589ea1eecd43befa86e3550d95aa1ae9d4350fa66e7b4cd54e9976f532db8a4614348bade8c9445191c4
theorem h2756_0 : d2756.checked b2756_0=true := by decide +kernel

def b2756_1 : List Nat := wordBlock 24 60 0xa8f405a8f341a81294a8116ea6ea1fa6e8f9a62e8da62d67a56fa9a56ee5a4fa1ca4f958a41fc4a41f62a3a8d8a3a876a3a7b2a3a68ca389b4a38952a27c55a27b91a175b9a174f5a0dfaca0dee8a0c278a0c152a00682a004989eb3b29eb3509e876a9e86a69bc4699bc4079b3f239b39ab99df3899de12991048990d8c987977987143985fc3985eff62b5fa62b59861fa6861fa066123316122706121476120e860a8c260a8605f7ca15f7c3f5e778d5e7667 ++
      wordBlock 24 40 0xb79c03b5da30b5d9ceb58f2db58ecbb4f351b4f28db4630cb462aab3ec49b3eb23b2b3f6b1d2ddb187d5b176deb174f4b174b7b17455b1738bb17265b07042b06e58af69a6af67bcad5c6ead5a84ac0b2bac0a05aadf0aaadde4a9d86ea9d748a98ae2a98a80a94261a941ffa9413ba94015a91989a918c5
theorem h2756_1 : d2756.checked b2756_1=true := by decide +kernel

def b2756_2 : List Nat := wordBlock 24 43 0xc8e614c8e4eec75af0c6d8dcc6d7b6c598bec502aec3c508c3c3e2c3c0bcc3c05fc3bf9bc3be70c2be6cc2bd46c1084cc0e2c8c061ebc05f9fbe6501bd55ffbd559abd54d9bd53b0bd4e17bd4bcbbc477bbc452fbb40dfbb3e93ba8ab4ba8a52ba898eba8868ba3974ba384eb9ee6cb9ed46b8ee04b8eda2b82d0bb82abfb79c65
theorem h2756_2 : d2756.checked b2756_2=true := by decide +kernel

def bad2756 : List Nat := (b2756_0 ++ (b2756_1 ++ b2756_2))
theorem ok2756 : d2756.checked bad2756=true :=
  (PointBits.Chart.checked_append _ h2756_0 (PointBits.Chart.checked_append _ h2756_1 h2756_2))

end Seven.GateBits.Sparsebeta1betaPlan142
