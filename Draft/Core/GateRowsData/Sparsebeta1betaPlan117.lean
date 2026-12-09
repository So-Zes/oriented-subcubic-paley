module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan117

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2452 : Array Nat := (wordBlock 8 60 0xe3000000e300a900e3000000e3000d00e3000000e300a900e3000000c10000a900000000c100c1a9c100c1a9c10000a900000000c100c1a9c100c1a9 ++
      wordBlock 8 60 0xa900000000000000000000000000000000000000c1000000c1a90000c100000000000000c1000000c1a90000c1000000e3000d00 ++
      wordBlock 8 8 0xa900000000000000).toArray
def d2452 : Chart :=
  let commands : Array Action := #[.directed (.high 4) (.low 4), .directed .zero (.low 5), .empty, .directed (.low 1) (.low 6), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x6926826926a2692682692290492288288290492288288 ++
      wordBlock 3 60 0x4924920924924924924922922122924922922122926a2 ++
      wordBlock 3 8 0x92492).toArray.map (fun i => commands[i]!)⟩

def b2452_0 : List Nat := wordBlock 26 60 0x94283aa4f29c293ca6624df92993566fe4717c79048b42411e388f2b51a3b6cbe8ec20123b067a8eac35a3a86048d5fa0a349d6a8d2745a313a968c40b02260af68981c8a247f3288173ce1bea088051faa003fec7fe1161ff84127f7aaf1fd79ea7f49119fcfc887f3e5d1f7bdcb7ddb91df0e1de7c37e49ec9e36781bc41de45ab71e997dbfe6eb684a271a11d8f68348cda0cf5e682e159a0a9b063bc7b96e05494e974f8c1b1ed2ab2d8088f8561cdb56c6fce4014f7d3c3a3a300e54b3c1da066 ++
      wordBlock 26 40 0xa45fa1290c2f0a3443328cc570a2e016a7aa6129ea8a3a76ece29d3abf673b1ba9ce36b67344119cbde7672ac959c85a1671ca069c308466f95c19bdc3ce6f4ab99bcd1666e1e999b74e466dbd319b6689a6d69179b499826d00dc9b1ab326c45489ae9b9e63c56097de8265dda5d968b63a59ccc2965df8e59771e965313253b21f
theorem h2452_0 : d2452.checked b2452_0=true := by decide +kernel

def b2452_1 : List Nat := wordBlock 26 60 0xbe5945ef4dd19bd0551eef9413bbdfa8eede16fbb616e6ed793dbb5e4c2ed724fbaab7baea1c24ba7da82e96090ba4ec32e706adb9b83fee2f0a6b7e8e4ad6b320b5a852acbc54fb2d7e96cb149db2bbc66caa411b29389eca2355b26efb2c900acb21133ac1f7a2b0604a2c0c594b015422c00a00ae6f8e2b9b8dcad9f882b5a852ad6a11ab5a0cead66a12b4e762ad20fb2affa43abe27f6ad6ee9ab123e2aaca37aaad54aaa59abaa7a47ea97893a63c3a698eaaca4d04e29257d4a48e86291ef10 ++
      wordBlock 26 38 0xc76ada31d95a4c7455631cca50c72d2331c5ee8c70d1031a5ea0c65f60b190d3cc6271c317647bc5bcfbf168363c584b5f10c18fc407223101c7ec404b8f10064fc3650330cad06c27af3309e114c1d938306aeeec1a25ab062326c17cd6b05cdd6c168ac301fd6dbfcd256fe53a7bf5c9c6fb2747be918bef98a9b
theorem h2452_1 : d2452.checked b2452_1=true := by decide +kernel

def bad2452 : List Nat := (b2452_0 ++ b2452_1)
theorem ok2452 : d2452.checked bad2452=true :=
  (PointBits.Chart.checked_append _ h2452_0 h2452_1)

def codes2454 : Array Nat := (wordBlock 8 60 0xc1000000c1000000c1000000c100000000000000000000000000000000000000c1000000c1000000c1000000c1000000 ++
      wordBlock 8 4 0x0).toArray
def d2454 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x888800008888 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2454_0 : List Nat := wordBlock 24 30 0xc7b038c5a2fac28f26c10a5dbdf695bae2b5ba512eb95e5eb95cd6b94608b94392b93d72b2d7eeb1d148acb03cabb456abb2b2abaefaabae36ab9bd6a89140a3584ea152e8a14fd8a142d4a14202a136949b144d9986049828fd
theorem h2454_0 : d2454.checked b2454_0=true := by decide +kernel

def bad2454 : List Nat := b2454_0
theorem ok2454 : d2454.checked bad2454=true :=
  h2454_0

def codes2461 : Array Nat := (wordBlock 8 60 0xa100000000000000000000000000000000000000000000000000000000000000000000000000a10000000000a100 ++
      wordBlock 8 60 0xb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d2461 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x40000000000000000004004 ++
      wordBlock 2 60 0x800000000000000000000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2461_0 : List Nat := wordBlock 24 10 0xe39d9bdd0d37cc1750aefa4dadce0fad37f0774a1a755467741f3673aa1e
theorem h2461_0 : d2461.checked b2461_0=true := by decide +kernel

def bad2461 : List Nat := b2461_0
theorem ok2461 : d2461.checked bad2461=true :=
  h2461_0

def codes2462 : Array Nat := (wordBlock 8 60 0xe30000000000000000000000000000000000000000000000000000c1000000c100c1000000c1000000c100c1c1c100c1c1c100c100c100c100 ++
      wordBlock 8 60 0x65000000650000000000000000000000c1000000c1000000c1650000c1650000c1650000c16500000000000000000000000000e3 ++
      wordBlock 8 8 0x0).toArray
def d2462 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 2 60 0x20000000000000404404045454444 ++
      wordBlock 2 60 0xc0c00000404070707070000002 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2462_0 : List Nat := wordBlock 26 52 0xc77083b1cb6dbc537e0b14d804c5267870d0045c2417fb052b1bc149b5f04a535be7dcd6f876dfbd5b40eed7875b74cde2d2e071b3b1806cc5f38b2be9b2c8be97b22ec26c84ddcb09dad6b24291aaacbdea776b1a5c33c69172e4a05f59279488496a5ba259b7528e22cc63721cc7e24cb5f610ce6b49259abf8746a44ce9a7510767f28799f340d52f42d118d1fd4057564db1e5f348f280cfd8cb213de2842a42808e2974004b08
theorem h2462_0 : d2462.checked b2462_0=true := by decide +kernel

def bad2462 : List Nat := b2462_0
theorem ok2462 : d2462.checked bad2462=true :=
  h2462_0

def codes2464 : Array Nat := (wordBlock 8 60 0xe300000000000000e30000000000c1000000c1e30000c1000000c1e30000c10000c1c100c100c10000c1c100c100 ++
      wordBlock 8 60 0x69000000000000008769e300000000008769e3000000000000000000c187c18700000000c187c187c1000000c1000000c1000000c100000000000000 ++
      wordBlock 8 8 0x6900000000000000).toArray
def d2464 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 3) (.low 3), .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x10000010000200280200280201208201208 ++
      wordBlock 3 60 0x8000007100007100000002cb0002cb200200200200000 ++
      wordBlock 3 8 0x800000).toArray.map (fun i => commands[i]!)⟩

def b2464_0 : List Nat := wordBlock 26 60 0x5f1837966c6cc59949c5636be357ea2395fa7c957e98fd5f7aa757dea6d560dee5265645498de4525e4f146b39351acb3946b14451a2c2142bb764b381392cdd3a4b371d52cd1044b343e92afa394a8460d260b9147bd2e5101bc144062b51017e844013450d169d425f59109540d4251c2cfb308d3cd3518f09d183c221a4f05f123b26be0ec996e3b25968ec8f8035ac840d694f635a50c4d692a734f9634d3a6c234e97f4d3a47334023e4cfd73033f59accfd4e1201ea8040400509ddab40e5c88 ++
      wordBlock 26 40 0x9f6aece7d8dd49f6312a7d89369efa67e731a4f9b94b226bef39992358660e72697ce7064d32ca8c369321cef1a82a8e3df7dded77ad5c9cf903a6fe633db805d1682f069a0b1626829aa9a09bf268244e9a08682681ef299b7eb566adabd97dac665dd119962bd9653c7d982fcf3600f2b5803be8600e97980236e6008da17c7584
theorem h2464_0 : d2464.checked b2464_0=true := by decide +kernel

def b2464_1 : List Nat := wordBlock 26 60 0xbc21e1ef08781bc1b60ef06c17bbb655aeed891bbb5c1eeecd19bbb2b76eecadabbac616edec0bbb68d4ee7c39fb5d1e12d3d6ddb4f5862d3d48eb4f2a9ed25834b485326d21404b4849ead200e6b2f61e2cbd0d0b2e2376c30261aeae55ebab952aea2a92ba876aaea0bdeb74990adc5ec2b71564adc4942b7118badbf9b6b6f9f5adbe7beb6b2bdad5101ab0e17ba7755869dd24da7746229dcb73a691ba698ae2ca623b0e988bafa622baa96c342a38fea28144eca04497a8110d4a04370280273e ++
      wordBlock 26 25 0x31db137c76b27f1d1756c699a2f114c77c43920710e3bcc4388cb10b693c42ca5b10b291c42a32710242dc351ae30b91a6c2e468f0b84a4c2e0fbb0b6ff5c1d2557066a83c199abf0227adbcfc836f08f2d
theorem h2464_1 : d2464.checked b2464_1=true := by decide +kernel

def bad2464 : List Nat := (b2464_0 ++ b2464_1)
theorem ok2464 : d2464.checked bad2464=true :=
  (PointBits.Chart.checked_append _ h2464_0 h2464_1)

def codes2468 : Array Nat := (wordBlock 8 60 0xe3004765e3004765e3006500e3006500c1e30000c1e30000c1000000c1000000e3e3c100e3e3c100c100c100c100c100 ++
      wordBlock 8 60 0xc1000000c10000000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d2468 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 2) (.low 2), .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x423423418418280280200200488488208208 ++
      wordBlock 3 60 0x200200000000000000000 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2468_0 : List Nat := wordBlock 26 60 0xa93a972a3dd77a8d3ff6a34c6fa57088e8e9792a3a582a8e92a6a3a486a8e8feaa3a398a8e0ad2a36843a8d9ccaa1598aa83ab9ea0be8da7aab2a9d5adc27556009d4d7627500409ca7ace7273d39c8ce0e72135b9a26b1e68900f9a169de681a27865fd661852f3757ded1d561506d999a5b40dff6b0b2f1a9361e67ca2b594780f64d396992b6ce5f82d3169a754510753d4418b7510538d44141f48f6d151540a1454f955153c09454e6f4f160243c57140f15a043c561f0007a58001963c005880 ++
      wordBlock 26 33 0x31f3022c75b7cb0e0c3dc243a0af99447be3f8def3b58bbb639dee9ff7aba7fadae9fa56ba7e842e9f64aba7d61ae7d166b9d45f2e749feb8cbabad41a64b4f9cd2cfbf7db36fabacad05eb0c88d6b26efeabe60fea80e1aa983f7aa4f450a93c812a4ed6ca93b312a4ec70
theorem h2468_0 : d2468.checked b2468_0=true := by decide +kernel

def bad2468 : List Nat := b2468_0
theorem ok2468 : d2468.checked bad2468=true :=
  h2468_0

def codes2469 : Array Nat := (wordBlock 8 60 0x0 ++
      wordBlock 8 60 0xa10000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d2469 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 1 60 0x0 ++
      wordBlock 1 60 0x800 ++
      wordBlock 1 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2469_0 : List Nat := wordBlock 24 3 0xb09c01b0869db07bba
theorem h2469_0 : d2469.checked b2469_0=true := by decide +kernel

def bad2469 : List Nat := b2469_0
theorem ok2469 : d2469.checked bad2469=true :=
  h2469_0

def codes2470 : Array Nat := (wordBlock 8 60 0xc1000000e3e30000c100c10d000000000000000000000000c1e300000000000000000000c100c100c1e3c10dc100c10000000000c100000000000000 ++
      wordBlock 8 60 0xe3000000c1000000e3000000e30000000000000000000000e300000000000000e30000000000000000000d0000000000e3c10000e3000000e3e30000 ++
      wordBlock 8 60 0xc1000000c10d000000000000c10d000000000000000000000000000000000000c1000000c10000000000000000000000e3e3000000000000 ++
      wordBlock 8 60 0xd0000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c10d000000000000 ++
      wordBlock 8 16 0x0).toArray
def d2470 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero, .directed (.low 1) (.low 7)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14,14],(wordBlock 2 60 0x40f046000000700000447644004000 ++
      wordBlock 2 60 0xc040c0c00000c000c0000800d0c0f0 ++
      wordBlock 2 60 0x406000600000000040400000f000 ++
      wordBlock 2 60 0x808000000000000000000000006000 ++
      wordBlock 2 16 0x0).toArray.map (fun i => commands[i]!)⟩

def b2470_0 : List Nat := wordBlock 27 60 0xa425589464278e87aaa74f21d1c9cd85bd39251be6f14cfcdcc77897d0bdd2b1664e5611fdcac03d3957dcc71f3173e3e1ea9c6b532b8d1b369189bc7230aec1c5eeabc88707a70ed89061c6edec2a7714845734b0358c2600859840082987f65d20fc4e5c1f7cc543e6b9d27cb4590f42fe49e6d2373c62398780ba52ebf5581cd945438555d87098fbadd5fad5b9eefdb6e02846d5fe12d7280e1a9ab26b448c2156936fead25ead59d3eda427be648111589021980f7e91295c832d2b8fd2a57026307d109707d38c9 ++
      wordBlock 27 40 0xff4cc63f0e80fbd94d997b29a6ef652ebdeca5a6bc40c017416f3ce47e35bb1476434431d5687360ed0d3e1f8b7645716a57161e01bac38c1e585a1626fb23cf5f62776bec0e9d7d79c9aeaa9f8dd43ceeb64d2e16c6409ed14be2d9b8e71b369c4366c6226cd86e8d62781aac09e5556dbd6aacf22d5588233a6d5d4f4d898ca94ab7dd2825c1
theorem h2470_0 : d2470.checked b2470_0=true := by decide +kernel

def b2470_1 : List Nat := wordBlock 28 60 0xa2e1dcaa2e1986a1e5724a1dc114a1b68d4a1ad2c4a1ac80c9f2e8ba9f289cc9f112169ed34fc9eab0309e93c0f9dbae419d3591a9cd435d9cb44819c2fa3d9bdfa359bac55d9b67e049b2859a9a21bda999f1dd9947f7c992309999225e1991f049991bcfd991aff99899d81982d1f9981cfde981a4fe98164ae981485a9814486979fde99797a3197964c1979449997933c19790f0196aa41d94ff5bf91c6a1791c688f91c626f91c60e7904bccc8f50f3c8f144e08985522892080689204f6892036e892005e88607bf835f25f805d078 ++
      wordBlock 28 40 0xab15542ab15534ab154fcab154eeab1516eaaaeaaaaaa96b7aa9d903aa9d8bdaa9d893aa9d877aa64a3fa952e6ea94f5c6a926871a913c51a8f7a21a8ecea1a8c8bd1a7514c3a745cf5a743529a69907ca656e11a63f0dba50b2baa4986e8a495cf2a48fe26a48fe18a48fde0a48fdd2a431998a3cc116a3c7f3ea39b4f0a381436a2e1e48a2e1e1ea2e1df4
theorem h2470_1 : d2470.checked b2470_1=true := by decide +kernel

def b2470_2 : List Nat := wordBlock 28 60 0xb91f644b83e054b837460b7ea1b2b7ea16cb7ea142b7ea126b7e99c4b783269b767039b74ae09b72ebd9b72c0f9b5de20bb5ad7b0b59fdacb436258b423dc4b41e8c9b36d0a9b32e600b2f3e96b2d0fefb265125b2542f8b235222b166817b07016eb070144b07011ab0700f0b03d29fb037014b037006b036ff8b036feab036fdcb036fceb036fc0b036fb2b036fa4b036f96b036f88b036f7ab036f6cb036f5eb03085ab01adacb01ad66afffea0aea9dcfadaca3fada1481ad9ff12ad6a4e4ad6872ead3d2eeac5416bac4b8d3abd0cb5 ++
      wordBlock 28 40 0xbf4886bbeb3de0beb1345beb12ffbeb12d5beb12b9be9225fbe92251be92243be92235be92227be92219be9220bbe921fdbe921efbe921e1be921d3be921c5be921b7be921a9be8c5f5be766cdbe633c9be63375bd38665bbfdcffbba00a0bb7bb5fbb7b0abbb6063bbb5f4e3baaf3b6baae1d2ba8caaaba8ca80ba8ca56ba8ca2cba5d2acba26012ba0fdb3
theorem h2470_2 : d2470.checked b2470_2=true := by decide +kernel

def b2470_3 : List Nat := wordBlock 28 45 0xc857dc3c817e00c7e6a22c7654a3c75c662c667d3ac647f1dc62ebf2c5f0117c5f0109c5f00d1c5f00c3c5d094cc5bfe36c5bfe28c5bfe1ac5bfe0cc5bfdfec5bfdf0c5bfde2c5bfdd4c5bfdc6c5bfdb8c5bfdaac5bfd9cc5bfd8ec5bfd80c5bca7bc593612c5879bac58792ec446aacc434a8cc431faec4054bac403a5fc368158c2a9f9ec1dcf8dc1cb86ec02afadbfecff3bfa6febbfa0ba7bf70387
theorem h2470_3 : d2470.checked b2470_3=true := by decide +kernel

def bad2470 : List Nat := ((b2470_0 ++ b2470_1) ++ (b2470_2 ++ b2470_3))
theorem ok2470 : d2470.checked bad2470=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h2470_0 h2470_1) (PointBits.Chart.checked_append _ h2470_2 h2470_3))

def codes2472 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e30000000000000000000000e3000000e3000000c1e30000c1e30000c1000000c1000000c100c100c100c1000000000000000000 ++
      wordBlock 8 60 0xc1000000c10000000000000000000000c1000000c1000000e3000000 ++
      wordBlock 8 8 0x0).toArray
def d2472 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 2 60 0x808080000080806060404044440000 ++
      wordBlock 2 60 0x40400000404080 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2472_0 : List Nat := wordBlock 26 60 0xc834f1b1b8ed4c5ed56b153542c530cdb0e0c3dc27993f08a4bfc20907f06c1bec175a6f04f7e6c02abdef3b58bbc81a8eec6aefbaffefeeb69afba5cbbae96fc2ba4babae57fdeb64d49ad10046b43dc5ac8ad8bb20704ec69137b0c88d6c00e4aaed9142b44758acef002b28fe0abb700aa27902a89ddb2a25434a69687a963faea58ec5a8d7e18a35f5fa8d465ea25c5528553109e41e5278ffec87cf1b1d8f8df71902ad8231fc5f5614171a9ac590849d3425a14c6e268d9d8413471100cd923b
theorem h2472_0 : d2472.checked b2472_0=true := by decide +kernel

def bad2472 : List Nat := b2472_0
theorem ok2472 : d2472.checked bad2472=true :=
  h2472_0

end Seven.GateBits.Sparsebeta1betaPlan117
