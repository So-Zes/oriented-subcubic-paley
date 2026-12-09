module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible0Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible0Rows0

def input0 : Chunk := ⟨0,
      wordBlock 15 60 0xca9b9a2b44168dad499ac708b7119e2ad05a58c0818d835b87250e9620dd42ea88811d827b151b0a965590ad2562dccc999c3340168d2e009d90bca27ad503ae0d9c3b0881115a232546b2949735aa8d9d204a6695006b28d7b1b127630ee4a60ddc40991372a2e64ad005a26b56e6b0c ++
      wordBlock 15 60 0x949335b69db5400af6d6002c495c92d001a36f524eadb21bc46b8a14179630306240d8e1d143ad885750daa230464099c540c2a6155b2b5958d73206674cd105ab4b88274c2f2a9e9140f382d708c221444488d151eca565ccaaa1e74c129da5441ace35a46c01d8d3ba2985771826405 ++
      wordBlock 15 60 0x88d35a5ac086408d1b1a92c877115e28d05958d2e1d5441ea86751d026b15130ab85652b0ee644cd0a5c613ae182e706ae19845488ce51e2a585cd2aa2e748d2aa0d813baa986771c2640dcf15a06b56618db35b67248eb6a3b64f6cab6d5922d246800d5b5c003d247adb15b6324c7b6 ++
      wordBlock 15 21 0x181234b6866511226b682e51026696d6b6d4b7ac248759893433c8c9919a32206ad0f4960bac44d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible0Modes.m260.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨0,
      wordBlock 15 60 0xa3674812998d381a803594eb59d7b1b029624ec625c94c1bb8813205644dca85992b401689cd189a97756e6b0d21b045a0c4a18dc392c75b906c21b046428ec556eab256402cc85a01356a7a4cf5ba0b441b0889515aa325c7b3a4034ec6b49d7b3b0096253201644ad009a373526eadd ++
      wordBlock 15 60 0x8a915e4756616935a4cc5a1d92ca4da361725b06c664b21d045b88cc15682d2c6050c4e18d835b87250e971d5641ba85c10cc222146628ec13d8a8d854baab95590ad2562dcc88599333816802d1a9aa138027642f299e973d6a81d105c20d9c3b0881511aa2b4464a8d671e2e525cd6a ++
      wordBlock 15 27 0x466d0bb40ed2858a06611910de2ca66240c499d6c436a8c811932ad9594d05ae224444d8f652c3487618d043328e81eb14172⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible0Modes.m268.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨0,
      wordBlock 15 60 0xca9b9a2b44168dad499ac708b7119e2ad05a58c0818d835b87250e9620dd42ea88811d827b151b0a965590ad2562dccc999c3340168d2e009d90bca27ad503ae0d9c3b0881115a232546b2949735aa8d9d204a6695006b28d7b1b127630ee4a60ddc40991372a2e64ad005a26b56e6b0c ++
      wordBlock 15 60 0x5648b491ab6bd6d876d15b6324ca499adb4edabdb68dbd5b643788d714282f2c6060c481b1c3a2875b10aea1b544608c81338a81854c2ab656b2b1ae640cce99a20b56974c2f2a9e9140f382d708c221444488d151eca565ccaaa1e74c129da5441ace35a46c01d8d3ba2985771826405 ++
      wordBlock 15 45 0x3d2dad6d694f52ded0d28d05958d2e1d5441ea8e81358a89855c2b295a14c17383570cc223445488ce51e2a585cd2aaa835ac6bc8d813baa98e13206e78ad035a30b52e6acc2ada6248c6d9adb39248ed93db28db⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible0Modes.m278.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 15 51 0x5e516b0c54d91e72b288d7146e2ca46268d2f1d5242ba867919a24594aea9ad544eaae4593ab29207540ed81e705d60bb418b866711a633547898f1d22ca47548eb96132cce6554d2b233c5958e961d5442eaa965570aca581d71aca3c54b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible0Modes.m284.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨1,
      wordBlock 15 54 0x16b211ae24285e58c0b189e363874b4ea91d5542ba8891112a22646688cd5212a5754d42a2655722b195942b596079c17583170cca199c409881b1ada3c4c78e901522ca475cb0996152cce6854d2b9a5a4678e961d5442ea9ac5570c0eb8d651e2a585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible0Modes.m284.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨3,
      wordBlock 15 58 0xb2ac1aa8cd24858b2a1816313c696ce4e1d143a5a75490cf222646688cd522ea6a14d6a9ad944eaa5b54c2b275650aca482e505da199c336881311a6235c46d8cd51ada3c4c78e901522ca459cb0996152cce6854d2b9a5a4678b2b1a5c3a589ac552caca58d651e2a585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible0Modes.m284.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨7,
      wordBlock 15 51 0x11a20c4d18d034bc74b4ea92335466c91752baa89b513aa2c152daae055c8b2756502ca482ed062e199c33688db15222b8468a8d611e3a45848b391d123aa475cb33995534ae69690ee233c5958c4c1d5442ea867544c2ca581d705ce3594b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible0Modes.m284.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨8,
      wordBlock 15 47 0xb5909cf1b1c3aa475551122334466a9081212a5755160b596079c333866d10a23c4478e9011202a405c8b0916522ce475cb0a9667342a695cd2d21dc4678c0818983a5875510baa19d4440a262075c4088d651e2a585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible0Modes.m284.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨9,
      wordBlock 15 47 0x9e992b2c6702cdc7548eaaa334466a909522ea81854b0a96d5702ae35acb062e118440d88d711b6339478e9011202a405c8e891d523ae565cb0a9a1534b48cf14682cac6040e961d5442ea867511040eb82e710222344d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible0Modes.m284.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨10,
      wordBlock 15 40 0x3134867919aa45d4aeaa26d52dac9d5940b2920d5c230885111ae236c66a8f11202a405c8b091672c2a6854d2d233c5958c08189834b874b10baa19d4440a261652c17388111aca3c54d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible0Modes.m284.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨11,
      wordBlock 15 56 0x22bc4e60b29181331346278d2c1a5b3aa4857521026b55136a2754582a5854b6ab81571aae4593ab281652417582ed062e118446b8cd51e22404480a901722c245948b391d123aa475cacb995443b8a341810313075510baa2205130b296075c173881111a2359478a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible0Modes.m284.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨12,
      wordBlock 15 46 0x1352c8f0313469510cda6b5513aa96152daae055c6b292079c18b84610cce19b468a8f1d2022405480b916523a247548eb96152cce6854d2b9a5a43b88cf146830206970e96219d4440b296075c40888d11aca585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible0Modes.m284.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨13,
      wordBlock 15 60 0x59471a2265596522ca86048c681a543aa07549072a15d444a8cd5212a45d4aea9ad544da89d5160ab81571aae4593ab281652417686651036236c5488ae119aa34546b08d6d202a45848b2916723a247548eb95972c2a6854d2d21dc6260d2e1d2c3aa885d544c2ca581d705ce3594d2a ++
      wordBlock 15 2 0x141aa15e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible0Modes.m284.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨21,
      wordBlock 15 49 0x4d08265c6268c741c9c3aa48cd91d0245948ba95c5338a6b5513aa961530aae055c8b275652417586510cda234c46d8ae11a2a3c447898f1d22ca47448ea961132aa69410ee233c51a0e961d5442ea86751982a59594b0cc223446b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible0Modes.m284.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨22,
      wordBlock 15 58 0x168e9216265c5e58c09189e36387270eaaa171433c88911132334466c9085212a5714d6ca2c15702ae45632acc56502ca45acb0cca204c40d885115c235b47888f1d202240548b091d12c22584cb0a9a1534a269690ee233c6040c4c1d2c3aa885d5110233051310cc22044d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible0Modes.m284.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨23,
      wordBlock 15 59 0x103a490b1650363874b4ea91d5542e2866519a23364842909522ca45d4ae295d5338a81854b0ab81598ad6581db05d60bb432886650cda204c40d88d311b62b847888f13202240548e896112c265854d0a9a5134b4a3418103a5875510baa19d44408cc152caae1866110222344d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible0Modes.m284.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨24,
      wordBlock 15 54 0x145a921626586058d2a1d143aa085c50cf242048ba95c5338a6b54d6ca2c152c2a61593ab2816524230866511a6236c66a8d151ac235b47888f131e3a40448b091652c2a6854d2d233c51a0c08189834b874b10baa19d4440a26152caca5881111a23594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible0Modes.m284.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨25,
      wordBlock 15 58 0x1330cac9959446b890a121627305160bcb189a34b075490cf242148b29175338a6b54d6ca2754582a5855c0ab9164eaca0594903b60bac23088131036234c46d8d151ada3c4478e901122c245948e891d532a88cf146830206260eaa21754440a26152caae1594b102223446b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible0Modes.m284.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨26,
      wordBlock 15 53 0x1a543a2883d50cf23364842909522ea6714d6aa06144eaa5855c0ab9164eaca481db0ca2199433688131036234c46d8cd51a2a3c4478e901122ca4744b089615342a6944d2d21dc4678a34181034b874b1110233054b2ab85652c330881111a23594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible0Modes.m284.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨27,
      wordBlock 15 59 0x4858997181634a87270ea9215d42e285d911323364842909522ea5714aea9ad540c289d55c8ac65598ac9d594903aa076c17686510cca19b4409881b10a2236c5708cd51a2a404480a916523aa5844b099615342a6944d2d30206970e961d5442ea88811982ca5866110223594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible0Modes.m284.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨49,
      wordBlock 15 47 0xe3aa879d171a2ed4cceab8d656b1a76b12d99dd44c2bb866f0ce639cca9b9e0b3c4e78cd13ba30f52d6b0bd639b26b64e6c9dda19b5159c334696a82e309d70bca2a6694e12aa0d651b18775531c26545cf15a26b4616b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible0Modes.m284.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨50,
      wordBlock 15 42 0x2d69b4296d4cf4b68ba56b6b1a76b12d99db34ba8985770cde19cc7399e0b461eb09d617ac7364d6d0ada1bb50b6a26d45644cce19d70bca27a554cd29c256b1b18775531c2640dca8b9e2b44d6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible0Modes.m284.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨52,
      wordBlock 15 53 0x3d2d7a8545da9825333aae35952b2b56b4ad6d6046c41d8b3b4a76952d99db34ba29866b1826382c88b91773c16882d13ba96752d6a5bd613ac2b585ec9ad939b2776856d0cda1bb509913338668d2d505e513d2aa6695506b28d6b1cf15a26b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible0Modes.m284.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨56,
      wordBlock 15 56 0x6f0ce301c753ae475ccf291e52bd2da2a745d28bb5656ad655ad2b5b58b3b1a7694ed625b33ba89754aea9e18dc3378e172a2654dcd159e3744c689dd181a30f52deac4d599ac2f64d6c9cd93bb4376a16d44da8ac3b99c338c2794545cec61dd54c33b951744d68c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible0Modes.m284.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨57,
      wordBlock 15 50 0x36aeb0ed674cda89d733d2da2e94852999dac3b6676cd2ea2619ac3378e0b204640cca899e0b3c6e80ad105a26344de8c3d18bac2f58e6c9ada15b433686ed42da89b51587733867944f4aa99a5813b18775530cee40dca8b9e2b44d6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible0Modes.m284.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨58,
      wordBlock 15 57 0x31ae68dad519b37378671d4eb89e96bd62a2a745d28bb5214aca5595ac095a53b5876cd2ea25d52baa786370cde304c70b90232066544cf1ba02b40d68c0d187a96b52deb0ad639b42b6866d0dda85b5136a2b3867184f4aa8b9d334b027630eeaa619dc81b95174616b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible0Modes.m284.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨59,
      wordBlock 15 55 0x1b575b3736a2794af4b68a9d176a609550eb2a5656ad69620ec59da53b4a96cd2e8a5d53c31b866b0cde304c7058e172046782cf1ba02b4416898d137a27752d6a5bd615b26b64e6c9dda15b433686ed45670cf289e955173a669604f0cee545cf15a26b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible0Modes.m284.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨60,
      wordBlock 15 60 0x6444d1a1b5338c071d4eb99e523ca57955454e8ba5176a7014e0eb5a56b6b021604ac59da53b5897512ea95d53c2bb866b0cde380c70590232a2654dcf05a02b44c689bd13ba303461ea5ad4b7ab135666c9ad939b2776a16d44da8ac3b9c613ca2a2e7604ec61dd54ca8b9e2b44d68c2 ++
      wordBlock 15 3 0x183376aeb0e6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible0Modes.m284.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨61,
      wordBlock 15 54 0x322e366a71d4eb99e523ca57a58f4b6879d6b2ad696042c095a53b4a96b0ed99db34ba2986370cde304c70b9023222e45dcd159e37405689dd181a30f52deb0ad617b26b64e6c9dda15b433686b0ee670ce309e513d2aa669604ec61e19dd135a30b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : GammaIrreducible0Modes.m284.check models[2]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨62,
      wordBlock 15 54 0x1876b46d71d4eb99e52bd2c7a5b454eb5b5812b167634ed2a5b34ba89754aea9e15dc60990332a06544cd15a02b44c689dd181a30f52d6ac4d615b26b64e6c9dda15b433686ed42da89b51587738c27944f4aa8b9d334b1877553206e545d135a30b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : GammaIrreducible0Modes.m284.check models[2]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span260 : GammaIrreducible0Modes.m260.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input0 (by decide +kernel) h0)

theorem span268 : GammaIrreducible0Modes.m268.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input1 (by decide +kernel) h1)

theorem span278 : GammaIrreducible0Modes.m278.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input2 (by decide +kernel) h2)

theorem span284 : GammaIrreducible0Modes.m284.Ranked models[2]! GammaPrefixes.p32 0 27 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p32) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p32) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p32) input5 (by decide +kernel) h5))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p32) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p32) input8 (by decide +kernel) h8)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p32) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p32) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p32) input11 (by decide +kernel) h11))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p32) input12 (by decide +kernel) h12).append (ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p32) input13 (by decide +kernel) h13)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p32) input14 (by decide +kernel) h14).append (ModeRow.Ranked.leaf (j:=12) (ids:=GammaPrefixes.p32) input15 (by decide +kernel) h15))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=GammaPrefixes.p32) input16 (by decide +kernel) h16).append ((ModeRow.Ranked.leaf (j:=14) (ids:=GammaPrefixes.p32) input17 (by decide +kernel) h17).append (ModeRow.Ranked.leaf (j:=15) (ids:=GammaPrefixes.p32) input18 (by decide +kernel) h18))).append (((ModeRow.Ranked.leaf (j:=16) (ids:=GammaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=17) (ids:=GammaPrefixes.p32) input20 (by decide +kernel) h20)).append ((ModeRow.Ranked.leaf (j:=18) (ids:=GammaPrefixes.p32) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=19) (ids:=GammaPrefixes.p32) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=20) (ids:=GammaPrefixes.p32) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=21) (ids:=GammaPrefixes.p32) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=22) (ids:=GammaPrefixes.p32) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=23) (ids:=GammaPrefixes.p32) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=24) (ids:=GammaPrefixes.p32) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=25) (ids:=GammaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=26) (ids:=GammaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.GammaIrreducible0Rows0
