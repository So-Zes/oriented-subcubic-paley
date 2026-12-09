module

public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible12Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible12Rows7

def input0 : Chunk := ⟨48,
      wordBlock 18 60 0x89802270116b4494b86d721dac908d694a8a72a29d13a8076a035a91c2a518b00aec033b32a2ccca063682320096d443b511120496b84a421ada875b22cd9935ae90daab366cc488889622b58aa662aa18ab862c258b29642b0933aa946ca71429c6cab386c0eab04aec132b1422cc68b33a815ac08e962235930aeac60055b023b587242c448 ++
      wordBlock 18 1 0x1992⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible12Modes.m858.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨49,
      wordBlock 18 53 0x29c58116b449aa84b5a1a1b870b61d94876b22c1d928ce4b4b932b6a4f1a9462c42bb11c2cca8096d44448125ae129084b7a1d6ca7242cc4886a622a988aa862c258b28242b09282e946cb11a2c52b056b018d608e94295910bc8454b92a229d10ab180156c0637823b50a36443b2115ae1c90ab482c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible12Modes.m858.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨50,
      wordBlock 18 60 0xa260497386e722a23ab28419100656c24f10969428f10a46045ad876521dac8a9822af1928ce4ac9936aa90d6a50ba9d12a8076a035a91c2a518ab192c42bb12a2ccca05378156b0624025b5125ae1a9086b6a1d6ca86d6a520053ba1a988aa662aa08aa864a0ba41ba9c6cb11a2c50bb33aacd2a0a564454b92a2028d9115ae2ad9a437ac448 ++
      wordBlock 18 3 0x22b7406140259d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible12Modes.m858.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨51,
      wordBlock 18 60 0xa44aea0b5a8676aca5b33a6cd0b0656c199208980227008bd8427010ea8494b126aa121e848ba12d6870b61cad8734a22368ad6642a892b264ca9a446a9d94a80d6a11bab192c02bb00cec0ca04b7823200a37829b584a421ada872562cd9a436aad230a67622b08aa862ae18b0962ca5a71b2c12ab04aec132b34ac18d610bca4aca0637843b2 ++
      wordBlock 18 9 0x2ccc90666a129884bba1a5c870561d548889a4c0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible12Modes.m858.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨52,
      wordBlock 18 55 0x199a06440195b093c449aa84b5a1ad6872b62a608abc64cad9332a91aca744a9d13a9182a470a93c6a518ab694156b0624023b40a6d44448125ae1a9087256a0dea86d6a520ab48c299d10dce1a988aa662aa08b0962ca59282e4ceaa4172905ea41ba90eea51a2c50bb14a0454b908cec0f20a364456ba437ac448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible12Modes.m858.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨53,
      wordBlock 18 50 0x898045ad86b5a221d92bcaa518b00aec0f6b32a025b510dac43b5111221290875b223b58b3669c90a837acc4888a9622b58aa862c2590ac24a0ba417290eea51b29528a71429c6cab386c12bb04cec508b31a2ccea056b023a58687a4aca932a29d10055b023b586b7a1c908ab66ad20⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible12Modes.m858.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨54,
      wordBlock 18 55 0x1992089802270093c44270116b448f21252e4235932224ccaa9462c033b332814de0636824d9096d443b5115a4496b84a421d6ca537aa4d9b312014ee88a8222a58b0962ca590ac2905ea43ba946ca71529c6cb03aac12bb04cec508b31a015ac08e961ca8888d64ca8a83c6ac60b03c8156c8724290dea8366ad20⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible12Modes.m858.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨55,
      wordBlock 18 60 0x113a4498a84a621a168a89a2ae6a44aea09da9386c4e904e5015ad064402260089c022f6093c42559096944270116b448ca848ba12d686b5a1b5c88982422b908da42a892d2ea01da80d6a074a81dac02bb01dac0f6b1324136c062402320096d428de84a42a4d9b113a22a088ac24a0ba4172905ea41ba90eeb04aec1330635a42330637843b2 ++
      wordBlock 18 9 0x22b638ae92a066b02a6c48db12b4259d0a1604333⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible12Modes.m858.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨98,
      wordBlock 18 54 0x720cea41dc48b9aa66702a5cb4ba744a9d13a81d2ada5b332b111ac5b5b201dc80d72364c9d874689d1a3598956a6d5c9b27293a94dea86d6a4d9ab48ec44ec5a572323d0dad906c646719a5c68275a0b16a275a99da417a946ea53bac12ab34ab2099c9ac74333d0dcd91acc4571c1b2a437aa0d9c45b3416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible12Modes.m858.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨99,
      wordBlock 18 50 0x6687a9daca83daada5b00aec0f6c40bb46f2686d1c16b72121c9b2a837b10dec4db3436b641b1906e66159985e669719b9c6a161a898a417a90eea51b29c54b04aec133b1422c528c8a9722b5c8cc3412bd0ac34332d0dcf4708d1c2a9d10ab1831710d1a219890a437aad20b1123416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible12Modes.m858.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨101,
      wordBlock 18 57 0x2a5a5721a1c1ad721c29d12a7652a01db1326cccac407b2635d0aa346a8d1bc9c1b572121c9b2a537aa1b5a9366c44ec437b176cc9c834169641b99850661599898669719b9c68275a0b1682d5a19d6a161a8986aa86905ea43ba946ea53ba9c54a71b2ace1b34ab1754c826720b5c8a832330d1ac3470a66241a1b5a437b2320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible12Modes.m858.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨105,
      wordBlock 18 60 0xab096c4e9c585b2374d0cab472a66079ab61726a9ca7072d2e95aca74629d94a93c6ada5b10aec470b13271318c4d7316d6c88d72318c8d9342a8d1aa346cad1bc99a90726caa4d9b3123136cc9c8198566617998986a261aa996aa86946ca71429c6cb142ecc68b34a322a0c8ad726b0c9cc34332d1c2347326a9829d1066241ca48ab4831690 ++
      wordBlock 18 2 0x66669ca0b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible12Modes.m858.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨106,
      wordBlock 18 52 0xa94c3277472d2e9d12a76b2ac64c407b102ec42b716d6c5c4b2635c9d8740a9d1bc99a90706d694dea86d6a4d9a94834169641b9985066e71a0b568675a8586a961aa986aa81cb8aa417a906ea43ba946ea54a29c54ab386c468b142ecd2ac5d532099c82c720b5c9ad7470a7292290dea8366c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible12Modes.m858.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨108,
      wordBlock 18 54 0xc4b5b432b6ad669d13a91c2a518ab696cdaac446b23646a6d6a0dea86d6a4d9a9482ad23c437b2323d0dad905e641b99850669799b9c682d5a19d6a161aa986aa66905ca417a906ea43ba9468b04cac50bb33ab209dc82d7412bd04cf4333d0dcd91ac6a981c1aa72a22c0f266241a1b5706ca90deb1123116c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible12Modes.m858.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨112,
      wordBlock 18 60 0xc595b46b504b58135c04e5013ac066482364093c425610969444c9113384549116b448f21252c49aa848ba12d686b5a1c2b8734a2a1e8b076423692b3b102ec42b7111ac446f2161c8d932635c9d87468d04b7814de08ed025b510dac496b872562adec437b136cc8c8f436b0a6762c258b2964a0bc826720b1c9ac7412bd04cf41738687b116c ++
      wordBlock 18 4 0x889d8199a10cce2a26⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible12Modes.m858.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨113,
      wordBlock 18 45 0x1992930b64cadc407b102ed1bc82320096d428de10dac444884a422aded192222258b2822ca590ac24a0bc8a8322a5c8ad726b0c9cc3412bd0ccf4373d1c23470a056b018d608e961a1e872a22235932a31710055b018de08ed443b286b7a1c90c5a43416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible12Modes.m858.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨114,
      wordBlock 18 57 0x346368696316560646022701133845ad8b0762c60909c24a33930b7101ec40bb1310c4c6316d6c80772635c9d8740add1a27468d053782320096d443b511120496b84a4223b5929231290c4db34169053ba1a988aa662aa08b0962ca590ac24a0bc82672171c8a9722b5c8cc326b1056b023a50a5661ca8055b21c908ab672320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible12Modes.m858.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨115,
      wordBlock 18 59 0x146e8889b105e056b41918066482270095642918109c04549116b448ca126aa122e84aa21cd2876522236889822270908da4ca9c407b102ec4c63201dc80d72260c98d72670d02b7468d04b782320096d428de115a6129084b7a1ada875b22cd990ecb176cc9c834169d192222a08b2862ce1c827720b5d1c2347300635b17100637b1690⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible12Modes.m858.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨116,
      wordBlock 18 49 0x427010ea849aa870b62a1b8b07716d6c80d72670d02b412de055ac23200a6d44448125ae12de86a4243b292923116bd1920299d88ac22aa08aa862c258b2964a0b933ab209dc8a832730d04ab412bd05cf4332d1ac34708d1c2b473006358454bc5c4018de10ec8456bc5a432320⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible12Modes.m858.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨117,
      wordBlock 18 60 0xc45531654c8dd32774d0cac12d604eb014a806440191808e90291810bda122e84b5a1ad6876b22a1e8abc6422b90bda4af2936ab101ec40bb2364c9d874233d1a2746cad1d2412de055ac189008ed04448125ae1a908b3664a48c437b2323d0dae2aa08aa862ca19282f26b1c9dc7412bd05cf470ad1cc829598687a423392a20456b86b7b416b ++
      wordBlock 18 2 0xc417b106e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible12Modes.m858.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨118,
      wordBlock 18 54 0x946316540656c1992089c045ad123c8494b86d721d948b0762c60908d64c88936ab10adc5c4b201dc80d7414bd09c342a8d1a2746f2063682320096d443b511120496b86b6b116bc4db0299d8889622b58aa662c258b2864ceac5d5322a0c8a972330c9ac7470a056b22235930ac23b5872422ad9c8c83416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible12Modes.m858.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨119,
      wordBlock 18 50 0x90ba82918126aa1a1b870b62c1d8b6964a33930b71318c88d72670d09c02320096d44448125ae12de875b223b592923136cc9c834648888962a998aa862ae18b28242b09282f22a0c8ad72730d1ac34708d1c2b4732056b018d610bca4ca8c5c40156c0637823b50a36443b2115ae1c90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible12Modes.m858.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨120,
      wordBlock 18 60 0x8a88e2a5892ac3105ec595b20a5c9dd340b5d1ad7472a0644019180656c25a50a3c429181132445ad86d721cd2876521dac8a86e2a60928ce4af2936ab101ec40bb10adc5b5b1712c80772035c98d740a9d02b74689d1a37474905378156b096d44448125ae1a9086b6a2cd992923169586a622a998aa822ca19282f20b5c9ac72771d1c2b2159 ++
      wordBlock 18 2 0x125ce1c6c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible12Modes.m858.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨121,
      wordBlock 18 57 0x22c2392e2a4c0b064601992089c02918109c048ca1252c49aa848ba1c2b876522236889822c1d908da42a8936ab16d6c80772035c856f40add19c012de08c8029b5125ae129086b6a1c95c45af2720d1920299d88a8222b08aa662aa18b0962ce1c5d5320b5c8a8322b0c9cc32771d04ab4173d0ccb4730c5c4346880637a2ad9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible12Modes.m858.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨122,
      wordBlock 18 57 0x32266061404528c41bb40b504eb019100646023a40a46044a81132448ca84b5a1ad68a9822c1d908da4ac9936ab102ec446b111bc80772035c8d9340f2d052f423304b78156b0636823b40a6d44448125ae1a90872564a48d0dac299d10dce2a988aa822c258b2964a0b933ab412ad04cc454b8687a4233930ac28d9c45b3416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible12Modes.m858.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨123,
      wordBlock 18 51 0x21d9ac417b1654089c21ad6876522c1d908ae4daac407b102ec4aa31310d1a2746f2d1d2412de08c8025b510dac43b51112212908b36710dec4db3436b10dce2a998b0962ca58b3864a0b933ab22b5c8cc326b1c9dc7412bd04cf4173d1c2823a58687a2235932a0156c08ed61ade87243416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible12Modes.m858.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨124,
      wordBlock 18 60 0xd1ad4195b089c04270116b448f21252e1cd2888762c1d8b1824235932224cca936ab101ec40bb111ac446f16d6c9d874033d052f4270d0aa34689d1a3414de0636823200936425b510ed44448115a4496b84a43116bc4db014ee0a67622a088a962c258b29642b0c826722a5c8cc326b1c9ad72771d04af4132d0cc015ac872a2223587243416b ++
      wordBlock 18 1 0x21254⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible12Modes.m858.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨125,
      wordBlock 18 54 0x8685a2a260646022700956425a50a4604549116b448ca126aa122e86b5a2260889c2422b908da4acec80772635c9d8742a8d1a34232008ed025b50a378436b84a422ade90ecb436b10dce22a088ac24a0bc82772171c8ac3412bd05cf4332d1c2b47300635842f28687b1710d1a2018dec45b31690c8c83416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible12Modes.m858.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨140,
      wordBlock 18 60 0x47648aa2631834ca0e32ccd1c15525cc96d626e50a5a529bc4a7a52a878aba4310b4ca334656d1c2d499d92da55252d4daac42b7111bc5b5b2161c8d9326f1d02a740add03cb4689d1a349ade31ed51d6b49ed5464ec437b1695c83672323d0dacca0b32c2d16164595b2099c82c726b1d04ab4132d04cc942e2687926354a0754c2b535af116c ++
      wordBlock 18 1 0xc6c9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible12Modes.m858.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨141,
      wordBlock 18 50 0x298d8ab1b31a212c1d4b6972235c8c6342a825a409ade2ac8d47b25212310dec9c83436bd19209b9c31420c52831c28ca0b32c2d161646159185e471411c6c475512c25531a322a0c8a972330d04af4173d0ac34332d1c2895ac25c409a1e460792670c5c40c7b2475b3116cc5a43416b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible12Modes.m858.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span858 : BetaIrreducible12Modes.m858.Ranked models[3]! BetaPrefixes.p331 26 56 :=
  (((((ModeRow.Ranked.leaf (j:=26) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=27) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=28) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append (((ModeRow.Ranked.leaf (j:=29) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append (ModeRow.Ranked.leaf (j:=30) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4)).append ((ModeRow.Ranked.leaf (j:=31) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=32) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6)))).append ((((ModeRow.Ranked.leaf (j:=33) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=34) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8)).append ((ModeRow.Ranked.leaf (j:=35) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9).append (ModeRow.Ranked.leaf (j:=36) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10))).append (((ModeRow.Ranked.leaf (j:=37) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=38) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12)).append ((ModeRow.Ranked.leaf (j:=39) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=40) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14))))).append ((((ModeRow.Ranked.leaf (j:=41) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=42) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=43) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17))).append (((ModeRow.Ranked.leaf (j:=44) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=45) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19)).append ((ModeRow.Ranked.leaf (j:=46) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append (ModeRow.Ranked.leaf (j:=47) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21)))).append ((((ModeRow.Ranked.leaf (j:=48) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22).append (ModeRow.Ranked.leaf (j:=49) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23)).append ((ModeRow.Ranked.leaf (j:=50) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=51) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=52) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=53) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=54) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=55) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible12Rows7
