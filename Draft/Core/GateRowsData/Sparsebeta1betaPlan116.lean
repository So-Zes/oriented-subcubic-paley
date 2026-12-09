module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan116

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2388 : Array Nat := (wordBlock 8 60 0xb000b000000000000000b00000000a1e3a10b00e300000000a10b00e30000000b000b000000000000000b00000000a1e3a10b00e300000000a10b ++
      wordBlock 8 60 0xa10b0000000000000000000000000000000b00000000000000000000000b0000a10b0000000000000000000000000000000b00000000000000e30000 ++
      wordBlock 8 8 0xb0000).toArray
def d2388 : Chart :=
  let commands : Array Action := #[.directed (.high 5) .zero, .directed .zero (.high 5), .empty, .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x88aaa8aa74baa4ba88aaa8aa74baa4 ++
      wordBlock 2 60 0x4aaaaaaa8aaaaa8a4aaaaaaa8aaaba ++
      wordBlock 2 8 0xaa8a).toArray.map (fun i => commands[i]!)⟩

def b2388_0 : List Nat := wordBlock 23 60 0x4ecd7e9d04ed38ddba4e39d497c3292625523988a44d8d485012900a151ee80a3d4f74799da8f138d1dbbea391f946d8ea8d1bc5190b6a2fbe945a76c8ab8c91445722632a447b4c8860890f94f21cd1a434f2c8608490ae4721370a4228688446190836721042041d804830f3d04f25a078c740a68680b6fd0041d9fe2b73f7fc27ef4ccfd93d9fafcd3f2f5e7dc8acfa6539f27233e033e7b706c6b26f0b5121116c201cfc7826fef02fccf ++
      wordBlock 23 40 0x82a40f04b20e0837fc0e17b8177ef0259ce03877c04b6b804bcf00018dfed6fbfb55b7f1a50fd9e91fa1103f1c9c7dee30fb4651f56083e868c7cccc8f98421f2c7f3e4b987c7708f85801ef83e3dcaf87b4ae8a40dad46ef3a8b8635125bea1b56d423eba822534ff99e9f5d2d3d8e3a78c43
theorem h2388_0 : d2388.checked b2388_0=true := by decide +kernel

def b2388_1 : List Nat := wordBlock 24 60 0x7ba0a87b989e7b90947b832e7b5daa7b382676f02576caa176a51d767f99765a15763491760f0d75e98975c40575a939759e81759925758e6d7578fd755379752df57508715d3f2947ccc447a7404781bc475c384736b447113046ebac46c62846a0a446909046832a46807c467b2046559c463018460a9445e51043acf64387724361ee433c6a4316e642f16242cbde42a65a4280d6425b524235ce4215a642104a41fada41f57e41eac641c542419d0f41778b ++
      wordBlock 24 40 0x80f4a080cf1c80a998808414805e9080390c8013887fee047fc8807fa2fc7f7d787f57f47f2fc17f0a3d7ee4b97ebf357e99b17e742d7e4ea97e29257e03a17dde1d7db8997dab337da3297d9dcd7d93157d6d917d480d7d1fda7cfa567cd4d27caf4e7c89ca7c64467c3ec27c193e7bf3ba7bce367ba8b2
theorem h2388_1 : d2388.checked b2388_1=true := by decide +kernel

def b2388_2 : List Nat := wordBlock 26 60 0x612af8182e01e60b402982c2a460affd97d1fd65f47f457aa4bc5c894e56a30a35a0986567d5c159f56d567076759c1d916415ff590226564008f58feccd61fe71562698148188a520621d4416304d1196d32cc804baddb12e16ae4b85a912b60a34ad8275268476499f1b1267462499b16122681c46244c910dcfd44373e10e4f1a400f358f3ed863b60ba4ed82e33858308dcf46336b1904d6ccbb35445c8d2ff4334bfcf8d0842933a5030ce94063317f2ccc5fc12e593d09a56eb204fea0811a24 ++
      wordBlock 26 22 0xc7439431d0e18c19573f0655c1b3c6a2aca8597b2a15ee95a9129e3c15a3f3e1e888c5fa0d47e08182f21e931fe73ef3c9cc99f96c3bdc5afdfef6442d1d8d10fc6139b5184abe6
theorem h2388_2 : d2388.checked b2388_2=true := by decide +kernel

def bad2388 : List Nat := (b2388_0 ++ (b2388_1 ++ b2388_2))
theorem ok2388 : d2388.checked bad2388=true :=
  (PointBits.Chart.checked_append _ h2388_0 (PointBits.Chart.checked_append _ h2388_1 h2388_2))

def codes2394 : Array Nat := (wordBlock 8 60 0xb00e30000000000000000000b00e3000b00e300000000000000000000004700000047a1e30065a1e300650000004700000047a1e30065a1e30065 ++
      wordBlock 8 4 0xb00e3).toArray
def d2394 : Chart :=
  let commands : Array Action := #[.directed (.high 2) (.low 2), .empty, .directed (.low 1) (.low 5), .directed .zero (.high 4), .directed (.low 2) (.high 2), .directed (.high 4) .zero]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 3 60 0x34a24924934a34a24924924c24c68868824c24c688688 ++
      wordBlock 3 4 0x34a).toArray.map (fun i => commands[i]!)⟩

def b2394_0 : List Nat := wordBlock 24 30 0xc77506bea941b33c1462fb865db7ad5a2e4756d4d25244a84ebb784808804668133fee74393b6b37e8a3364c562e5d532a63a623b09f23a5e31cf2e81cf2e31b527e126502125fa40f062a0f06240cd30b0cd055078c7d078c73
theorem h2394_0 : d2394.checked b2394_0=true := by decide +kernel

def bad2394 : List Nat := b2394_0
theorem ok2394 : d2394.checked bad2394=true :=
  h2394_0

def codes2404 : Array Nat := (wordBlock 8 60 0xe3008700e3000000e3008700e3000000e3008700e3000000e3008700e30000 ++
      wordBlock 8 4 0x0).toArray
def d2404 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x1210121012101210 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2404_0 : List Nat := wordBlock 23 15 0x18a2d6b12029614c7abf5f99739462e278459e403ae5bf937faf6627a7cb93bc9276f689014ca81d70e225a
theorem h2404_0 : d2404.checked b2404_0=true := by decide +kernel

def bad2404 : List Nat := b2404_0
theorem ok2404 : d2404.checked bad2404=true :=
  h2404_0

def codes2406 : Array Nat := (wordBlock 8 60 0xe3000000e3000b00e3000000e3000b00e3000000e3000b00e3000000e3000b ++
      wordBlock 8 4 0x0).toArray
def d2406 : Chart :=
  let commands : Array Action := #[.directed (.high 4) .zero, .empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x555555555555556564656465646564 ++
      wordBlock 2 4 0x55).toArray.map (fun i => commands[i]!)⟩

def b2406_0 : List Nat := wordBlock 22 60 0x4786c90d8664336b90c5a4430bd90c04842f6690baec42e0f90b59042a0a9082a641ffe102f9340b39502a37409e25024db4088b501f7f3e6608f96d43e5098f91783e3b28f8c1c3e25b8a2d0f28a984a27b3289414a2257287ea4a1cfb2403b48fe3f23ee448f8e323d8d48f38723c3648adda22a1f8895bc222c10882fa21ab708682e219600862d221809085d76216b207d4cb1f48747cf6f1f33047ca131f1d947c4b7 ++
      wordBlock 22 40 0x813c4a04c648126da0470881116a041ac80fbf9fb9017ed94dfb3a57ec3ddfae497eae6dfa8ed7c8bc1f20427c7651f1ae67c60e1f158a7c4b71db92b760e4dd80e575b88dd68c77582f5d5e0f756d85d58b3755815d53577542a575d9147c7191ef1847b1a91e9bc479c391e460
theorem h2406_0 : d2406.checked b2406_0=true := by decide +kernel

def b2406_1 : List Nat := wordBlock 22 8 0xe184d3728d1db33cf59ee7d5358343c6dbaa1826df49
theorem h2406_1 : d2406.checked b2406_1=true := by decide +kernel

def bad2406 : List Nat := (b2406_0 ++ b2406_1)
theorem ok2406 : d2406.checked bad2406=true :=
  (PointBits.Chart.checked_append _ h2406_0 h2406_1)

def codes2412 : Array Nat := (wordBlock 8 60 0x8700e300e300e3008700e300e300e3008700e300e300e3008700e300000087a1e3000000000087a1e3000000000087a1e3000000000087a1e30000 ++
      wordBlock 8 4 0xe300e3).toArray
def d2412 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.high 4), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x311131113111310390039003900390 ++
      wordBlock 2 4 0x11).toArray.map (fun i => commands[i]!)⟩

def b2412_0 : List Nat := wordBlock 24 36 0xc22adbbb337dacbe6a60d38b60331a5904e05834985279c352770350fe5c4b48b349d816436ce542a9d242a1d13ceefd3c4bd03c3e9c383e5f370e093674872def4825f0c221833d2183371ef2ba1ec27e1904e3128d33128d301136380f79640d28c70d28c20aa85b0807c1
theorem h2412_0 : d2412.checked b2412_0=true := by decide +kernel

def bad2412 : List Nat := b2412_0
theorem ok2412 : d2412.checked bad2412=true :=
  h2412_0

def codes2438 : Array Nat := (wordBlock 8 60 0xc1000000c1000000c1000000c10000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d2438 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x888800000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2438_0 : List Nat := wordBlock 24 3 0xb90ec9ab9747a1b4f0
theorem h2438_0 : d2438.checked b2438_0=true := by decide +kernel

def bad2438 : List Nat := b2438_0
theorem ok2438 : d2438.checked bad2438=true :=
  h2438_0

def codes2444 : Array Nat := (wordBlock 8 60 0xe30000000000000000000000e3000000e3000000e3000000e30000000000000000000000c1e3c165c1e3c1650000000000000000c1000000c1000000 ++
      wordBlock 8 60 0xc1000000c10000000000000000000000c100c100c100c100e3000000 ++
      wordBlock 8 8 0x0).toArray
def d2444 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 2) (.low 2), .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 2 60 0xc00000c0c0c0c00000767600004040 ++
      wordBlock 2 60 0x404000004444c0 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2444_0 : List Nat := wordBlock 26 60 0x6b49879abf9fc6a45929a7541767f2b899f34d161f61418617a65f9595d7dc2905e6f6e96a886b5a58391610bce58221155d06f851cf4d944e8cc50f460d2fedfd4aa19d12798e7497a209239411453df950a5e9c424c6e4f83bc03dea000f1139436baf88d2030533efb64beccb32f42a00b54b7b2d2d5a8b0b094285f338a050ac25fee58977b2624fdb007e30171ef5f4c7ac15219b741061764317a1fb85cdb5c16a0c604be56310536a84021880bcae3c2e957e0a00a6c11dbaa023c20c06ade0 ++
      wordBlock 26 40 0xa13ecd27d5b469e323ba78889e9d8dc5e750a349c89d0e7066999a36c6a684753961d0ee54db3194ebc3e4b8fc98ee6c8238ab568c7112a2f6c068828dfe2009ac86da44e1a3b6785429da121c2180fa6ae03539a7fd0f19f54f1e79cc271e699c678a27c9e1f3e176e5b39d939d1729d80dc8b3d0714e835c40bc36fb801dbc84b6
theorem h2444_0 : d2444.checked b2444_0=true := by decide +kernel

def b2444_1 : List Nat := wordBlock 26 60 0xbe1d1cef87467bdd211ef5ac0bbd69ceef45933bc0fe4ee9b232ba6c27ae760cab941b9ae5066bb8d3182e3465ab8d0b02df2beab786a9edb2d1ab5bdc2ad0b675b425936ccf9dcb33d85acc60c0b318042cc6006b2f27daca07c6b2143b2c7328fb10a67ac2aebeb0a9602c010c0aefd942b7dbe0abea7deafa6f4abe89e6ae7a02ab9dd2eab9a23aac198ea4a891a929f02a357a4a7cf4d29b22c4a58606e95e283a4e1bf291c652a3935628e4a3ea37141a89aa96a165ce2859026a16393a84fc8c ++
      wordBlock 26 23 0x320d2f4c7e9b3b1de6cec77927b1cb9ebc72e2131cb87ec7089bb189e14c59cc1b149aa5c41a4d30d1ffac3460db0c4baec129af7043d16c02a54efc8ee3beb45a6facca7be8da5ef877a3
theorem h2444_1 : d2444.checked b2444_1=true := by decide +kernel

def bad2444 : List Nat := (b2444_0 ++ b2444_1)
theorem ok2444 : d2444.checked bad2444=true :=
  (PointBits.Chart.checked_append _ h2444_0 h2444_1)

def codes2446 : Array Nat := (wordBlock 8 60 0xe30087000000000000000000e300000000000000e300000000e3c100c100c10000e3c100c100c100c1000000c1000000c1000000c1000000 ++
      wordBlock 8 60 0xc100000000000000c1000000e3008700 ++
      wordBlock 8 8 0x0).toArray
def d2446 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 2 60 0x8c00008000802444244440404040 ++
      wordBlock 2 60 0x4000408c ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2446_0 : List Nat := wordBlock 26 57 0x31b89f7c5dad7f10dc5bc350ea30b831cc290ed3026c67be8a45ef3f149bc1a9cef0444cbbb4a6ed7de28b4f5902d3d17eb4843cac39138b06b332ba89e0ae7b34eb70ed4ad509fa9dd0c4a6a3ede988b92a62258a8110c2a0433f27d86269ec28624de74793749c64840d791fd73e47aac791c52de320f528c7b65225bffe8937b9a2493de8912359f83d537e0c1adee395a7b7b949eda34a7b434e9a2722a688162da17c5663cb0616f2fd5560f4193b864446418b0ff8f88
theorem h2446_0 : d2446.checked b2446_0=true := by decide +kernel

def bad2446 : List Nat := b2446_0
theorem ok2446 : d2446.checked bad2446=true :=
  h2446_0

def codes2450 : Array Nat := (wordBlock 8 60 0x470000004700000047000000c1000000c1000000c1000000c1000000e3006500e3006500e3006500e3006500c1e3c100c1e3c100c1e3c100c1e3c100 ++
      wordBlock 8 4 0x47000000).toArray
def d2450 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5), .directed (.high 2) (.low 2), .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 3 60 0x800800800200200200200418418418418288288288288 ++
      wordBlock 3 4 0x800).toArray.map (fun i => commands[i]!)⟩

def b2450_0 : List Nat := wordBlock 24 60 0xc150d0c10b16be6825be42a1bd6079bceff9bb5627bb0b1fba6d82ba4e74b60cb0b50af2b37507b2b973b26e65b26383b248e1b1d80fb0cab6b0a528ad06ceac9642aa0892a932cca88fe3a70232a39652a357d4a30432a100549bd2e19b8ea99b87d99b3b5a99521d9942c3992c9999163998a4ec987717981cd0980edc96866695f02c8e0bf68de61e883bef7e1d507dd20276e8047151df5e71ca585bdc5102b75101f34c04b7454f7d454d313c4fac3c4bd8 ++
      wordBlock 24 12 0xc7c3adc75321c5c630c5b670c590c2c56b68c395c8c34abac235aec2102ac1c6fec15672
theorem h2450_0 : d2450.checked b2450_0=true := by decide +kernel

def bad2450 : List Nat := b2450_0
theorem ok2450 : d2450.checked bad2450=true :=
  h2450_0

end Seven.GateBits.Sparsebeta1betaPlan116
