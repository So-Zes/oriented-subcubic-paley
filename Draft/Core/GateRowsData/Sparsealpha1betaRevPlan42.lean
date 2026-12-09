module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsealpha1betaRevPlan42

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1573 : Array Nat := (wordBlock 7 60 0x6501940650194065000000000000000194065019406500000650000065019406501940650000000000000001940650194065 ++
      wordBlock 7 4 0x65).toArray
def d1573 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 1 60 0xeaaffaaeeaaffaa ++
      wordBlock 1 4 0xe).toArray.map (fun i => commands[i]!)⟩

def b1573_0 : List Nat := wordBlock 23 39 0x1ea8a43d52d07ab1e0f569e237c5c3f86190a3791db3263d026c7a0c80f42231e850a5936b5099541d7a693af5f875ee3cebe111d9f0d499b04ae4d9de2608bc4d378a72c114e9566cbcfc89127a1dbbd43b9c6e53bcd7112dc144d37759fd95fe0b2c0e7660b90cc196d994723329d9
theorem h1573_0 : d1573.checked b1573_0=true := by decide +kernel

def bad1573 : List Nat := b1573_0
theorem ok1573 : d1573.checked bad1573=true :=
  h1573_0

def codes1576 : Array Nat := (wordBlock 4 60 0xb0000000b000b000b000b00000000000b0000000b000b000b000b000000 ++
      wordBlock 4 4 0x0).toArray
def d1576 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 5) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 1 60 0x404444004044440 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1576_0 : List Nat := wordBlock 21 30 0x22bdff231bc9a360cfe6e2e2c2987c02748bc3a6449d2a0ceb21e760c1baeb09e0a0cf12347831d3e6f69f839d00c2e7b3053da3c1ed6ccf6ebc7b8b53dcea1ef208f7c227bf683e0359f0778f8632
theorem h1576_0 : d1576.checked b1576_0=true := by decide +kernel

def bad1576 : List Nat := b1576_0
theorem ok1576 : d1576.checked bad1576=true :=
  h1576_0

def codes1577 : Array Nat := (wordBlock 7 60 0x3400d010c043010c043003400d010c043003400d010c043003400d003400d010c043010c043003400d010c043003400d010c043 ++
      wordBlock 7 4 0x3400d).toArray
def d1577 : Chart :=
  let commands : Array Action := #[.directed (.high 1) (.low 1), .empty, .directed (.high 5) .zero]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 2 60 0x664444664466446666444466446644 ++
      wordBlock 2 4 0x66).toArray.map (fun i => commands[i]!)⟩

def b1577_0 : List Nat := wordBlock 23 60 0xa7c4b94cdfd30497060b308c1afd983b5030777ce0ef2ac1dfdd83c07f07d5360fd54c36fe7874a3b13372e2551ec2ed958633530c9c061947cc32de42aa7c856ef68b8b0a1732a02e6ce85d35b0be5b66f48bedfec09c0eec382927705374e0a935c15703832ea7075e8e10bf9c521d38e5b071b842e46b99c3b8e38815d710aeee21cc1c474946461c8cf9b51eb02a3de0f6474a2c74854325d5864ea98d7efe1affe6363c486d2e20e0e7e ++
      wordBlock 23 40 0x9c82f3397116751b34ee1f69dcad13b972a7732ecee7529ddeb93bf30a7aeff4fa5f69f90113ee2327815c4f13f29e31313c6ace78ec20658b60dc6241d81543cf5307cf7c0fa1441f5e1934ecb42252aa1d03d43a51287981d0f3f8a202c1446e744aeff0960d631cd4c664f7cd334e1a7402
theorem h1577_0 : d1577.checked b1577_0=true := by decide +kernel

def b1577_1 : List Nat := wordBlock 23 26 0x8a9a92de4025bcc9cb79c456f47dae03cb5c708af2faa81985303365627b87c868022d60b45ac352b58f0d6b22b2d6c60db55a40a7bbc1519991a44923b08148c6f091ae0995f7b325f88
theorem h1577_1 : d1577.checked b1577_1=true := by decide +kernel

def bad1577 : List Nat := (b1577_0 ++ b1577_1)
theorem ok1577 : d1577.checked bad1577=true :=
  (PointBits.Chart.checked_append _ h1577_0 h1577_1)

def codes1578 : Array Nat := (wordBlock 8 60 0xa10b0000000000000000000b0000000b00000000000000000000000000000000a10b0000000000000000000b0000000b ++
      wordBlock 8 4 0x0).toArray
def d1578 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed .zero (.high 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,49],(wordBlock 2 60 0x555555855554545555555585555454 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b1578_0 : List Nat := wordBlock 22 18 0xd1f3c3218715d2e05297f1975fc7cf4b278b5094c622b83f4b99e332a0f0d7e9c46192d3967f5ed7072854edc57138da1e
theorem h1578_0 : d1578.checked b1578_0=true := by decide +kernel

def bad1578 : List Nat := b1578_0
theorem ok1578 : d1578.checked bad1578=true :=
  h1578_0

def codes1579 : Array Nat := (wordBlock 8 60 0xd0000000000000000000d000d0000000d000d000d0000000d000d000dc10d000d000d000000000000c100000d0000000d000d000d0000000d000d ++
      wordBlock 8 60 0xd000d0000000d000d000d0000000d000d000dc10d000d000d000000000000c100000d0000000d000d000d0000000d000d0000c10d ++
      wordBlock 8 8 0xc10d000d0000).toArray
def d1579 : Chart :=
  let commands : Array Action := #[.directed (.high 6) .zero, .empty, .directed .zero (.high 6)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.run],[2,14,14,14,14,14,49],(wordBlock 2 60 0x455554454445444844555945444544 ++
      wordBlock 2 60 0x555445444544484455594544454458 ++
      wordBlock 2 8 0x5845).toArray.map (fun i => commands[i]!)⟩

def b1579_0 : List Nat := wordBlock 26 60 0x60b1f6588c49a624ff098ad48063bd1318fd7e8333b168cc30f733aa464ce38ef33db3bcd01f4c341ba44d04348341381cd04f2d34cf098d25bd234f1998d3f06d353d230d45bb235183e4d4618c356deb0d6273535ad150d67084359cd00d67435328c6c0ca31be328cb58ca32e4328da80ca36a7328e228ca3891328e47cca3934328edacca3b8036a2284da893436a62d4dc9d5737279f4dcaabd382d560e0b64d382f589fed0e67fb4d8e3bf24f8efd0e65b063996c221592577d649f49d92c8a5 ++
      wordBlock 26 40 0x5173b7145cf3e517435145d6845175c5d45de8e5177c8545f6585186f71453ac4515004945481c5152b614a335f53818214e069b53c31414bf8d052fe58d4b625e56f391d647725592122d6491dc59287c164b7f35930d4d63f9955b7d7cd6eb68f5c0176570e9365d096957eb23260c2ad183258060e02398390a260e86e583a6a5
theorem h1579_0 : d1579.checked b1579_0=true := by decide +kernel

def b1579_1 : List Nat := wordBlock 25 60 0x8427d94218ff210e82108898083d43441eac3e0f70eb07c334851761436aa161c36850e1b73870e1bc3871a21d173b133c248d3549469ae1e246b651236a788f53cc91907e4d338326a7279372f7c9ba1964eaff92760069337cf4c0643661b2573858a59d3445cef5b42819f0141b6b8a0dba5d0474be82552b42e276a1cf0550f0bee8787e143c483a1e272d1166b288fe6144a4b4a2651c513bef28a2a81443428a2b024515ba8e8b0b99458dd6a2d5a8516e2da8b9c9345cd54 ++
      wordBlock 25 40 0x778a713bc73b1e3bc3cf28b5779a38e3cd1ebde69084f348d57a013fbe5bd5df2e0fafc82527aaa73bd55835ea5d3f0572c682f3314179d5e0b462f05b32b8363a841bb3520e24b10737dc83aeb041e0b920d439907cdec83eda941fcdc20fec9107f73d83fe1bc1fec460ffa5907fd5d8401d7420128e1031e9083e78
theorem h1579_1 : d1579.checked b1579_1=true := by decide +kernel

def b1579_2 : List Nat := wordBlock 24 60 0x7a43617a193e7ec95c8ae5f78ae5f38ae68a8ae68692e86094c6cf976c9b976e8597a202984e5499b1e898e9b298f1bc9bb2ee9dd1b4af77e7b13230b270a9b17fdfb18d45b4808fb6321fb7f043b7f138b8a05bba960fe7fe22e823a6e8492ae86eaee89432e8b9b6e7d89ee904bee9104fe91175e9129be91208e913c1e91485e92063e92189e92a42e946f8e94fc6e9754ae9855ee99acee9c052e9db1ee8df3ae8ea07e8fa1be8ff62ee7984ef2d3fef2e65 ++
      wordBlock 24 40 0x2ed5f02ed5ef2ed7162ed7153bff503cb9ef3cba823c93a73c94cd42232442be8242c68c44419745573c44bef54717044d2e074d2e054d2efc4d2efa591c6659c51c594cb7595ccb5ba66a5dd8625f77926204b463a9cc63aaf264149a75d5767605c77615db77ea567858f8785a1e780dbf780eb47a125c
theorem h1579_2 : d1579.checked b1579_2=true := by decide +kernel

def b1579_3 : List Nat := wordBlock 22 12 0x8653821e28f87bfd64183196efca69be49a7366605729818169e67aa977d2a1b19
theorem h1579_3 : d1579.checked b1579_3=true := by decide +kernel

def bad1579 : List Nat := ((b1579_0 ++ b1579_1) ++ (b1579_2 ++ b1579_3))
theorem ok1579 : d1579.checked bad1579=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h1579_0 h1579_1) (PointBits.Chart.checked_append _ h1579_2 h1579_3))

def codes1581 : Array Nat := (wordBlock 7 60 0x3400d003400d003400d010c043003400d003400d00000000000000003400d003400d003400d010c043003400d003400d ++
      wordBlock 7 4 0x0).toArray
def d1581 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed (.high 1) (.low 1)]
  ⟨[.tip,.run,.mark,.mark,.mark,.run],[2,49,14,14,14,49],(wordBlock 2 60 0x554444446644445555444444664444 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b1581_0 : List Nat := wordBlock 23 60 0xa55f4b82f28b0e289e1d279c46fd788e2bf11c88e239d51522e42a616054c2b0aa0601653102ca9f45ccf18be51c18141a3026ac605ca8c0bf735b34a6b6e3ce3ba31c9c3739427e728684e51949ca38b52b9aea5853151908b7974d712868e29121cad27b95ab172b872e5726e3460746eb60a9d12d8b4db063d380c7a6f19036a321f54661e60cc4f21afd3836939071cff8e39ce1c783438f12c7be079ddd69584b4aea3aae47204d74357 ++
      wordBlock 23 40 0x9f4bfb7518b43609a86c1310d89a81b45143774a86f07f0ebe421ea9683d4cb07ab800f58261f3d2cc1fae17a8ea4c0ae4984915a30fd432640857d0546c5f288d855f7792136840253188c8c7b19c62f4ead849d5fa1441baa8c5cb518d1ea31bc5463daa8ceae6ba40d114c7622de7c4db7a
theorem h1581_0 : d1581.checked b1581_0=true := by decide +kernel

def b1581_1 : List Nat := wordBlock 23 44 0x24c34845f83d0006f9fda975cbaceb8dc7de49d3bc9be295e05f6532dc2028e032187270c0e4e59f51518ea1e28f607e2efb9b61f4dcfccf827b73fd16d52bc2f50685297f2970f052e81cad331a3d40d4804bec5cc5e01f04c03efe823ea504875a09103c122cb8245f9063df2749be4f7e5e9efd1f3dfd4e7bfc24f9df3
theorem h1581_1 : d1581.checked b1581_1=true := by decide +kernel

def bad1581 : List Nat := (b1581_0 ++ b1581_1)
theorem ok1581 : d1581.checked bad1581=true :=
  (PointBits.Chart.checked_append _ h1581_0 h1581_1)

def codes1584 : Array Nat := (wordBlock 6 32 0x25025000000000000000000025025000000000000).toArray
def d1584 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1)]
  ⟨[.tip,.run,.mark,.mark,.run],[2,49,14,14,49],(wordBlock 1 32 0x5000500).toArray.map (fun i => commands[i]!)⟩

def b1584_0 : List Nat := wordBlock 19 6 0x996d02c3e4c8ba15c965a5089a31
theorem h1584_0 : d1584.checked b1584_0=true := by decide +kernel

def bad1584 : List Nat := b1584_0
theorem ok1584 : d1584.checked bad1584=true :=
  h1584_0

def codes1585 : Array Nat := (wordBlock 8 60 0xc10d0047000d000d000d000d0065006500650065000d0065000d0065c10d0047c10d0047000d000d000d000d0065006500650065000d0065000d0065 ++
      wordBlock 8 4 0xc10d0047).toArray
def d1585 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty, .directed (.high 5) .zero, .directed (.low 2) (.high 2), .directed .zero (.high 5)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 3 60 0x88b28a28a20820828828888b88b28a28a208208288288 ++
      wordBlock 3 4 0x88b).toArray.map (fun i => commands[i]!)⟩

def b1585_0 : List Nat := wordBlock 24 60 0x5348fd4f799553c18c54c8284f99b65404915ba6b05bc2945bd2a85bd9885908235c0d9c5c173c5c1db05d2c3363b90e643f96645a62645f455f554861675064651a6474a2647fe6338cce3686b6379cda37aa08339b4c34c17635b22435b9be33d7d634cd3834de7235d7a837e4e037f24632d13a34f2bc3716de390c22391b87340bd834288e373c623832ea39398639499a3321f2355786364356365e2237424a3764be39572a334a4e99f9649c03c39d12ea ++
      wordBlock 24 40 0x225a141d4caa20c6fa275ca3276666275931266ce1287f142883aa27fac127fcd8307acf307f05306fb530c07d30ca3e2cdd072de61d2de7113ab2673cbf9f39a3c13ac7e53b38713a5759430cd947274940ef8d4324e2434a664162b24b5d964b5ea04b6c064c6dd94d76194b831a4bcf2c4bdc924be8fb
theorem h1585_0 : d1585.checked b1585_0=true := by decide +kernel

def b1585_1 : List Nat := wordBlock 22 20 0x2796b0adee238bcc8b2dbe20bfd12b0a352d745404005548c8f33c8718545c636c716f11c84287226d1777b75e038da9300787ba622945
theorem h1585_1 : d1585.checked b1585_1=true := by decide +kernel

def bad1585 : List Nat := (b1585_0 ++ b1585_1)
theorem ok1585 : d1585.checked bad1585=true :=
  (PointBits.Chart.checked_append _ h1585_0 h1585_1)

def codes1587 : Array Nat := (wordBlock 7 60 0x194065019406500000650000065019400d019400d000000000000000194065019406500000650000065019400d019400d ++
      wordBlock 7 4 0x0).toArray
def d1587 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.run],[2,14,49,14,14,49],(wordBlock 2 60 0x556666565664645555666656566464 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b1587_0 : List Nat := wordBlock 23 48 0xfa40e3053687113a0b2f4d0e77ee3a29fc7f0f093fbbe2a87ca3993ecb61229adfef37cbf05b9f24d957b9ca18c39532c7453f9128b11fafa9416cec7327d9416d0277cd94f147e9e897544f162ab5cf55b6a6b5c72173ec0b08aea5b79a0c3edd9885c52f139180b2fb18e2da5af474d69a8979a074bf7d6de5c65c0dafba3a8b9138df0afece46527
theorem h1587_0 : d1587.checked b1587_0=true := by decide +kernel

def bad1587 : List Nat := b1587_0
theorem ok1587 : d1587.checked bad1587=true :=
  h1587_0

end Seven.GateBits.Sparsealpha1betaRevPlan42
