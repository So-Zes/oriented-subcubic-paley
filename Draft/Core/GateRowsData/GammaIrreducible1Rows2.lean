module

public import Draft.Core.GateComputedColumn
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.GammaIrreducible1Modes
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.GammaIrreducible1Rows2

def input0 : Chunk := ⟨21,
      wordBlock 15 60 0xc98ba26f4a132a16602eb95eb35854b1096352eab6442ca15952b3c5e81cd59ac3a9911354675c4f2868b8d383aca95ad2c08dd51c33990333c668c5d614c899aa0b8c27a554e12aa0d6b1b0278e13206e8c2d4b8c8859c0b46a6a84f4ba998d381ad676052c62640aca85a2734626a5d ++
      wordBlock 15 3 0x181771626445⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : GammaIrreducible1Modes.m346.check models[2]! input0=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input1 : Chunk := ⟨22,
      wordBlock 15 60 0xca1b9503305689bd285a83352deaccd616eb95e375170ae675dcec2a58d4c331962b3c5e81cd0b9a83754eeacdd63ac3a9911338268dceb8a999d383aa875952ea9e19ac705903344ee8c5d4b4e30a8b9e40dcf15a30b52e346a6a84f299e975653ad676052c62640aca85a31352eeb0d ++
      wordBlock 15 13 0x32a66700d1a1aa03ca5a469595acc1dc14b8a9754b0cde2c4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : GammaIrreducible1Modes.m346.check models[2]! input1=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input2 : Chunk := ⟨24,
      wordBlock 15 58 0x1ac0d176a6895adae2a650dd035a16b4603cae79dd45c2caa5d56c885a07342e6b9d61d2c3a991135467182e319d713ae67a5345d2aa25654ad6963071c2e40cca899e37462ea5a61dce309d70dd54c33b90374616a5c6702d1a9e535331a7036052c62640ad139a31352eeb0d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : GammaIrreducible1Modes.m346.check models[2]! input2=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input3 : Chunk := ⟨0,
      wordBlock 15 60 0xa3674812998d381a803594eb59d7b1b029624ec625c94c1bb8813205644dca85992b401689cd189a97756e6b0d21b045a0c4a18dc392c75b906c21b046428ec556eab256402cc85a01356a7a4cf5ba0b441b0889515aa325c7b3a4034ec6b49d7b3b0096253201644ad009a373526eadd ++
      wordBlock 15 60 0xa361725b06c664b2adc6b60eb427b051baab621d9c54a8f6135a0874116e233055a0b4b181431386360d6e1c943a5c755906ea17043308885198a3b04f62a36152eaae55642b4958b73221664cce05a00b46a7642f299e973d6a81d105c20d9c3b0881511aa2b4464a8d671e2e525cd6a ++
      wordBlock 15 17 0x119b39d8866d672c176971650b140cc2322ca6b29a58696935a4cc5a1d92ca4d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : GammaIrreducible1Modes.m348.check models[2]! input3=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input4 : Chunk := ⟨0,
      wordBlock 15 60 0x433a88911702330466c8dc11cc23a0484291752b826b14d6c9cc544c289b5330a88552daae155c8ac65598ab995948b295672c06b816703b60b9c176831706ae198433686e11026234446d89d115222b845888c1519aa33946b68ee51e263c5480a916723a2584cb0b971731aa6954d2d ++
      wordBlock 15 58 0xd299a5438da966135328b05546aa916122c25826b0ba2294c7098e6d262e504ca0b9855342a68690ed21dc44b88af119b24284cb89cc146828da53a0b2916562eac6048c4c189b31a063a0ca8199834b66970d4e1c14393872b0e761d2d3aa4755102ea0e541ea84d50bb219b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : GammaIrreducible1Modes.m355.check models[2]! input4=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input5 : Chunk := ⟨1,
      wordBlock 15 60 0xa5894cda9c05384aa815506ac0d611aca55ac6b5b5731af035e46c095813b0a7620ec59d8c0b307694ed625b31b829754aeaa605dc33786771626380c7099027206e445c8bb9317286e540cc159e273c5680ad035a16b44de8c0d185a50b5066a5bd4b9aa735626accd613b273686ed42 ++
      wordBlock 15 54 0x2bbb5953b62373530c6e21cc73196232c6e898d331aa6f585eb9bd739b23364eed4a61dac3b98973226654ccc199a333806852d1b5a94b5406a82d605b3536a66f02e301c6139427442eb85d723c2278d4f291e953d2d7a84f58a859d173a2ed485291a52b4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : GammaIrreducible1Modes.m355.check models[2]! input5=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input6 : Chunk := ⟨0,
      wordBlock 15 52 0x46e914a62bac98b273c59b8bab179631346c70dce1cec3a2875490aea3344aea9dc55722b315732b275672ad6581e704ce0bb44698ce51dca3c4c8b291d523ae565cb33971731aa6554cea233c5958e961d5442eaa965570aca581d71aca3c54b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : GammaIrreducible1Modes.m356.check models[2]! input6=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input7 : Chunk := ⟨1,
      wordBlock 15 52 0x213c46b8b0b179630246c70dce1c1439d8754909aa15d4448889919a24254aeaa885550aae45662ae65612ad6581e705d6204c60a8d151c2a39947728f13202a45948eb95972cce5c5ccaa9a144678e961d5442ea9ac5570c0eb8d651e2a585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : GammaIrreducible1Modes.m356.check models[2]! input7=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input8 : Chunk := ⟨3,
      wordBlock 15 53 0x11ae28da5858b37179631366950e8a205d413a82d509aa19e46689175350a7314ee2a885530ab99593b01ae059c12b82ed0cda204c46988db182a33947328ee51e2640548b291672cce6354caa9a144678b2b1a5c3a589ac552caca58d651e2a585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : GammaIrreducible1Modes.m356.check models[2]! input8=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input9 : Chunk := ⟨7,
      wordBlock 15 50 0xea9205d426a8a811b8245d4aeaa2c152daae355c8b275672ad6580d702ce099c18b85610cda1b8446d89d115222b8468a8ee51e3a459c8ea91d72b2e599cb8b995533aa69690ee233c5958c4c1d5442ea867544c2ca581d705ce3594b0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : GammaIrreducible1Modes.m356.check models[2]! input9=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input10 : Chunk := ⟨8,
      wordBlock 15 43 0x5e58d8e20f5426a8cd1212a5755030a2c14cc2c2559cab59621445888c151a2a3b948b2916723ae505cacb96672e2e6554d0a21dc4678c0818983a5875510baa19d4440a262075c4088d651e2a585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : GammaIrreducible1Modes.m356.check models[2]! input10=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input11 : Chunk := ⟨9,
      wordBlock 15 42 0x133b1d52466891752baa81850b0a96d612ad6580d706ae118442888db13a230547328ee51e3a405480b91d7282e565cb8b99d534288cf14682cac6040e961d5442ea867511040eb82e710222344d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : GammaIrreducible1Modes.m356.check models[2]! input11=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input12 : Chunk := ⟨10,
      wordBlock 15 37 0x17963aaa91752baa8b05330a96d6b2c1ab84610ac2214446d8b11182a405c8b394172e2e6554d0a233c5958c08189834b874b10baa19d4440a261652c17388111aca3c54d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : GammaIrreducible1Modes.m356.check models[2]! input12=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input13 : Chunk := ⟨11,
      wordBlock 15 56 0x23364e60b29175630266160d2d9d5241ca85750cda3704740a1614cc2ae355c8b2756b2c0b381e706ae1184370885113a22c4460a8ce51dca405c8b2916723aa475ca0b95972e2e6354caa99d443b8a341810313075510baa2205130b296075c173881111a2359478a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : GammaIrreducible1Modes.m356.check models[2]! input13=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input14 : Chunk := ⟨12,
      wordBlock 15 44 0x31346950e2a213545c08cd122ea818593ab396079c230866d11b6274466a8ce51a2a3c7480a901722ca475ca0b95972cce6554cea9a1443b88cf146830206970e96219d4440b296075c40888d11aca585cd2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : GammaIrreducible1Modes.m356.check models[2]! input14=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input15 : Chunk := ⟨13,
      wordBlock 15 55 0x5948bab1c5439d87450ea9215d44488a8119a237048ba95d535b28b055c6ab91612ac9d59cab596059c0f385610dc2236c4e88a9115c230546728d151c2a40548b2916723aa475cacb98d532aa6754d0a21dc6260d2e1d2c3aa885d544c2ca581d705ce3594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : GammaIrreducible1Modes.m356.check models[2]! input15=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input16 : Chunk := ⟨21,
      wordBlock 15 43 0x12328ea92336474091754cc2a6155c8ae6564eace55acb03b60bac37088db13a228445288a9115c22c4468a8ee51e263c748e891d532aa67510ee233c51a0e961d5442ea86751982a59594b0cc223446b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : GammaIrreducible1Modes.m356.check models[2]! input16=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input17 : Chunk := ⟨22,
      wordBlock 15 44 0x39d88e8135b29985442ab9158cab31584ab2916b2c17686510dc2206c42889d1142229445708b11182a38547328ee51e3a40548b091d12c2668510ee233c6040c4c1d2c3aa885d5110233051310cc22044d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : GammaIrreducible1Modes.m356.check models[2]! input17=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input18 : Chunk := ⟨23,
      wordBlock 15 53 0x175630a06160c7419983aa483d5170237048ba95d540c28585330ae65612ace55acb03b60bb432886e11036214446d89d114a22b845888c151c2a39947728f13202240548e896133428a3418103a5875510baa19d44408cc152caae1866110222344d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : GammaIrreducible1Modes.m356.check models[2]! input18=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input19 : Chunk := ⟨24,
      wordBlock 15 50 0xbcb195038a87450eaaa33446e091752baa6b65160a661530ab99593ab5960bac23085610dc2214446d8ae11622339468a8f131e3a40448b0916531aa6554d0a233c51a0c08189834b874b10baa19d4440a26152caca5881111a23594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : GammaIrreducible1Modes.m356.check models[2]! input19=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input20 : Chunk := ⟨25,
      wordBlock 15 53 0x42f091945e58c2c1c143aa488c122ca45d4aea9ad942c28b05330a9855722c25593ab3956b2c0ed82eb08c2158440d885111b627445888d151dca3c74808916122ca47448ea995533a88cf146830206260eaa21754440a26152caae1594b102223446b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : GammaIrreducible1Modes.m356.check models[2]! input20=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input21 : Chunk := ⟨26,
      wordBlock 15 49 0x48c828b05e58ccc1d14466c916522ea6715330a8855722c25593ab396076c230881b11b627445088a51162233546728d151e3a40448b291d131aa6554d0a21dc4678a34181034b874b1110233054b2ab85652c330881111a23594d2a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : GammaIrreducible1Modes.m356.check models[2]! input21=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input22 : Chunk := ⟨27,
      wordBlock 15 60 0x92e05d58c4d1c5439d8754907aa15d444c9175398a7715030a8855722b195662b09564eace55acb03b60bac17684610ca21b8440d885111b628445288ae1182a339468a8e151cca3b94808901522ca4754b0998d532aa6754d0a30206970e961d5442ea88811982ca5866110223594d2a ++
      wordBlock 15 1 0x1cd4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : GammaIrreducible1Modes.m356.check models[2]! input22=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input23 : Chunk := ⟨49,
      wordBlock 15 52 0x674ce3a9d30d133a5694dd2ab8d6b2aee3634ed28dac4b669745304ee15dc3378e73262e54dcd15a16b4416942d335a96754e6b0bd639ae335ce6c9cd93bb4336a2b38668d2d505d70bca2a6694e12aa0d651b18775531c26545cf15a26b4616b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : GammaIrreducible1Modes.m356.check models[2]! input23=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input24 : Chunk := ⟨50,
      wordBlock 15 45 0x3581ad6d634ecc1dac4b6697052e8a619bc68994372a6e68ace159e0b44168c3d285a66b5066ac4d599ac735c66b9cd935b4376a26d45644cce19d70bca27a554cd29c256b1b18775531c2640dca8b9e2b44d6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : GammaIrreducible1Modes.m356.check models[2]! input24=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input25 : Chunk := ⟨52,
      wordBlock 15 47 0xce9a8bb52b4ac235adabb8d853b10762ced2a5b34b8a9745302ee09dc88b9177286e68acf05a06b42d6942d305a66b52dea9cd617ac7364e6c9dda1bb509913338668d2d505e513d2aa6695506b28d6b1cf15a26b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : GammaIrreducible1Modes.m356.check models[2]! input25=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input26 : Chunk := ⟨56,
      wordBlock 15 58 0x1a36b5456cdcde19c753ae47a5b42ce8a9d2c4a6e94e1ab2b56b2ad6d614ec59d8d3b2a7660ed29dac4b667751304ee18dc5898d1322ee4c5ca1b95372c2e58dcd15a20b44c6942d4b7aa735626accd617b27364eed0dda89b5158773386794545cec61dd54c33b951744d68c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : GammaIrreducible1Modes.m356.check models[2]! input26=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input27 : Chunk := ⟨57,
      wordBlock 15 48 0x61ccce99aa2b6a2784543ce899d386b3076b0ed99db34b8297452ea2618dca1b9637345670acf05a20b44c68c3d285a60b4cd6a0cd617ac7364d6d0dda89b51587733867944f4aa99a5813b18775530cee40dca8b9e2b44d6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : GammaIrreducible1Modes.m356.check models[2]! input27=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input28 : Chunk := ⟨58,
      wordBlock 15 50 0x310e31ae674cd1b5aa2b7867844f1a9e755153acad604acc1da53b5876cd2e0a5d14ba8985770c6e304c6899177286e585cb1b982b385681ad0b5a50b5066a5bd639b4376a26d45670cf4aa8b9d334b027630eeaa619dc81b95174616b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : GammaIrreducible1Modes.m356.check models[2]! input28=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

def input29 : Chunk := ⟨59,
      wordBlock 15 53 0x346d6cdcda89e115153a569595ac095853b107650eca9d983b4a76952d9a5c54ba2982770c6e408ca1b96172c6e68ace159e0b40d685ad105a2634c1699ad4b7aa7358e6c9cd93bb433686ed45670cf289e955173a669604f0cee545cf15a26b52e6b0c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : GammaIrreducible1Modes.m356.check models[2]! input29=true := by
  exact ModeRow.check_cached (by decide +kernel) (by decide +kernel)

theorem span346 : GammaIrreducible1Modes.m346.Ranked models[2]! GammaPrefixes.p31 9 12 :=
  ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p31) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p31) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p31) input2 (by decide +kernel) h2)))

theorem span348 : GammaIrreducible1Modes.m348.Ranked models[2]! GammaPrefixes.p0 0 1 :=
  (ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p0) input3 (by decide +kernel) h3)

theorem span355 : GammaIrreducible1Modes.m355.Ranked models[2]! GammaPrefixes.p3 0 2 :=
  ((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p3) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p3) input5 (by decide +kernel) h5))

theorem span356 : GammaIrreducible1Modes.m356.Ranked models[2]! GammaPrefixes.p32 0 24 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=GammaPrefixes.p32) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=1) (ids:=GammaPrefixes.p32) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=2) (ids:=GammaPrefixes.p32) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=GammaPrefixes.p32) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=4) (ids:=GammaPrefixes.p32) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=5) (ids:=GammaPrefixes.p32) input11 (by decide +kernel) h11)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=GammaPrefixes.p32) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=7) (ids:=GammaPrefixes.p32) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=8) (ids:=GammaPrefixes.p32) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=GammaPrefixes.p32) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=10) (ids:=GammaPrefixes.p32) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=11) (ids:=GammaPrefixes.p32) input17 (by decide +kernel) h17))))).append ((((ModeRow.Ranked.leaf (j:=12) (ids:=GammaPrefixes.p32) input18 (by decide +kernel) h18).append ((ModeRow.Ranked.leaf (j:=13) (ids:=GammaPrefixes.p32) input19 (by decide +kernel) h19).append (ModeRow.Ranked.leaf (j:=14) (ids:=GammaPrefixes.p32) input20 (by decide +kernel) h20))).append ((ModeRow.Ranked.leaf (j:=15) (ids:=GammaPrefixes.p32) input21 (by decide +kernel) h21).append ((ModeRow.Ranked.leaf (j:=16) (ids:=GammaPrefixes.p32) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=17) (ids:=GammaPrefixes.p32) input23 (by decide +kernel) h23)))).append (((ModeRow.Ranked.leaf (j:=18) (ids:=GammaPrefixes.p32) input24 (by decide +kernel) h24).append ((ModeRow.Ranked.leaf (j:=19) (ids:=GammaPrefixes.p32) input25 (by decide +kernel) h25).append (ModeRow.Ranked.leaf (j:=20) (ids:=GammaPrefixes.p32) input26 (by decide +kernel) h26))).append ((ModeRow.Ranked.leaf (j:=21) (ids:=GammaPrefixes.p32) input27 (by decide +kernel) h27).append ((ModeRow.Ranked.leaf (j:=22) (ids:=GammaPrefixes.p32) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=23) (ids:=GammaPrefixes.p32) input29 (by decide +kernel) h29))))))


end Seven.GateBits.GammaIrreducible1Rows2
