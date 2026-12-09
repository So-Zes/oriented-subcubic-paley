module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible12Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible12Rows6

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xe60853741550458d21654c638419324658519634695b1a608699a8c89a32c68cb9a3aa18eb863cad8f3aa528094bda62809a86e6a89ac1bab440ad306bc64af38abceaaf4aad076b43dad133b5102d4c1b5402dc54b734ae11bb9102e4c90d5ac53b51a37a320394816bd23b46d6e44e0e50c558518b1a520697056b12b1a36a5c959881ae0de ++
      wordBlock 18 34 0xaf3a6e09d14ec833a21640c654c9ad7058c28ca823c2594ac26a99ad4a039031521464ce8ed8e53b4972465d959a9326ace9ab6ab02bb40d6d485b911ae44c0cb9833a40d30434e90d6b438c2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible12Modes.m912.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0xb933b3206ccc8b5035d4a1766ce6e101b9826e991baa16ee91d07676101d99278675e8807a609e99a7ae31eb9cac3bab440ad3a6b500af38abceab44ced440b5306dc54b734ae11bb9326e500cc2b73280ccd935173d4a035300d4dd35751d5dc76344d9a2767496c5adb80376256d1b5ccc8f60ded8819d890b912333207a932bd22d5a45d1b5 ++
      wordBlock 18 23 0x1eb5bb963756f67a17ab52bd4ad5e8587a261ea99ad1a2b528af1b352b0d5cc9bb6376245e01e7a11ab02bb7656e405b911ae44c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible12Modes.m912.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0xccd8f5035d807832e60ce9034c10d3a438c20e60852f614dd054c11550458d21650c595318d10638419524658519634695b1a66a32808cb1a32e68eb863cad8f38a523694a026a89cc2b73300ccd935280d4dd356b1d5c4b5751d5dc7609dd846f6300d8d136689d9d24356b1a37a3203948175695d881b664e0e50c55858e88f3320d42d65c95 ++
      wordBlock 18 28 0xd5d5064481931a3da28f6aa5cd197653302e1660864c11950469439a82f57320e40c59951933a3c2b94ed25c919765662059a87a6a4c9ab3a6adacc5a73322⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible12Modes.m912.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0x57655664c59b3968055a07968daccc8b5035d807b6246d9b38b42d2d400b5ad2ee90d79239400e58539634e70a39e28eb8c3ae7138404f0b53c644f591567655dc55813561015c5457551681b5a101695bcc2b73280d44cf5173d4a035374d5ac75712d82776344d9d24b40335ed4e406560156806d5a5760de2e88ce60ecc4acbb23350153803 ++
      wordBlock 18 27 0xea0ecc5b0b4a9352053da24f6ab3246cc99b5274d8468b52835858d7323942158505a16332a0ccd1352b02ec88d40335a44d7b43a8793c2b4f58d3d69⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible12Modes.m912.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x4605519534704d299d518394d2a84bba1a5c870562a268ab9a2c238b2764373256b496d626c6c9b9429694a6f12a878c42d316b4ca33458b9195b49d85281b4a56d2da5518d547495252d4daa84b5a1ad686d721c2b870b622f68b076423690bda4b4b26b78ab2331ed51d6b49ed5464e872562ade935ac961632c2d16568b294a7b5535ae1ade ++
      wordBlock 18 14 0x31b251d124764a2a648ad922c1b8b58ca6b12a898c60d31e34ca0e32ccd166e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible12Modes.m858.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 59 0x2436b29674aa268888ca5a52a878aba431220ca33458b9182e498d929184b0752d644b6961ad688876226088bda2c1d908ae4ace92d2e4c88932b49ade51ec9484884a421d6c88ed62ade254a0961626e70a73031420c52831c28c78a3282ccb0b4605918564a1614c688b09642b09282c95ac25c41181e499c12c6031ec91d6c86b7a1c90⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible12Modes.m858.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0x29e94ab612ae91162e4644119184a0794749536aa122e84aa212d686d721cd2889822270908da4ac9932a64daa25a40a7202ab64cbb245db127b5535a6129086b6a1d6c8b364961626e70a73031c20c78a32e29161645d511816461411c54471b1285888a8222b08aa662aa18ab862ce1933a8942e4607926354b58642f229ed4c7b2475b14648 ++
      wordBlock 18 4 0x2abc61d5c318354868⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible12Modes.m858.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 57 0x979229694c433328cd162e460b91d104b591494b530b6122e84b5a221d8a9822c1d928ce4ac9296d4aad9315ad47b2525ae12de875b096163102cc52831c20c73031e28ca0b32c2d161646059185e471411c54475512c2586a62222588ad62aa18ab862c258b2824a0b256b0971026c61181e499c129594b1821ca890bca4a88⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible12Modes.m858.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 54 0x87570a5a529e94c433328cd162e464412d64520ad494b536aa1a1b8734a1d948a9824a332ab64cbb245db127b55193947b252121496b86a421ada875b22cd926e70c40b3142cc52831e291616459591858471b21a988aa622aa08aa862ae18b2864a0b26c60a635310ad29594b584a7b52ac80c7b2475b22ad9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible12Modes.m858.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0x460551d53521a1497384bba1c138a89a2a588b274942b26c409b942ad84aba4310ccc488328cd19104a1c12d634b6954833521c14d4b848ba12d686b5a1cad88bda2a608b6964ac992d2c9ade29480aad9315ad1d6b4a365484886a424d6b254a09b9c3102cc5083142d1850461612c2586a622aa08aa849b184a0754c2b868794d6b86b7a2ad9 ++
      wordBlock 18 7 0xa4f1328d929b587368a530314c0ca0e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible12Modes.m858.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0xb042ec4e94a06d2d635252d4d4b642b59a1e66e51a0766a991aa66700adc033702a69d12a744ea11bab696c02bb01dac4c9b332acdaa475ad464e66255a9b5705adca4ea537aa1b5ab48ec1b2b113916164595927714b095905c64179906e66971a099682d5a19d6a275a99da417290eea51bac132b33aacd2a498d5281d530ad91ac706caa0d9 ++
      wordBlock 18 2 0x722354973⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible12Modes.m858.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 58 0x534a1c1737282eaca5b042d26364a0792c1d4b69546ca51bc9a076700cdc88872d2e911ba7652a0f6ab696c02bb03dacca84b48147b2686d1c16b726ca9c90a837916164605918564755128584b095906e66141985e669719b9c6a161a898a43ba946ca54a29c54b04aec133b14a2cc68499c12c60a744146486624290deab482c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible12Modes.m858.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨16,
      wordBlock 18 50 0xa517aaca54a06d482b64079ab61706b5cb4bb10aec4704b481c1b5a537a9c90a86d6a4d9458591656461611d5449dc52c25531a1906e66141a19d6a265aa586aa62905ea43ba946ca74a2c468b142ec52bb34a126354a5652c606a981ca88a7442a0f1475b19890686d690dea8366ad20⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible12Modes.m858.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨17,
      wordBlock 18 59 0x1c930a919aa5a5459b1460e519a14708521a2aca1b13a6cd0a4644126604a0794daa640b99b9468695a918702a5c1ad721c1c888a76b2a01da81daac64b01dac4c945db14d69706d5c848a537aa1b545859165645d5118504a1619856662619a5c66e71a09d682c5a0b568675aaa1a417a90eea51bacd2a460792635519219890686d690de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible12Modes.m858.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨18,
      wordBlock 18 50 0xb13a54d4b6ad869d13a93c6a518b00cec4c9475ad9a906a6d5c16ba436aa1b5ab48d161645959185046159185e4a1612c2566159985e682d5a8586a675aa586aa61aa996aa869468a54a2c132b11a2c508b142ecceab34ad181e499c1281d4a5654670530adaa6072a219890686d5c1b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible12Modes.m858.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨19,
      wordBlock 18 60 0x4604ea5304606d191046461281b51d25482b520cd4870536a9a0766ad65ab61700cdc870729c29d12a76b2a518b00aec033b03daccca45db147b266a41a1b4705adcbb2a837aa4d9a9481175446141185849dc59a5e66a619b9c6a161a8986a961aa996aa85cb8aa417a906ea43ba9528a7152ace1b04aec468b1422c50b6a98198907292290de ++
      wordBlock 18 1 0x2a1b4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible12Modes.m858.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨20,
      wordBlock 18 57 0x1191a72235166c51cc94973474412835520cd494b66649a1a56ad65ab61700cdca89a80d6ad18b00cd4c4866255a9b5705adc9b2a436a9c90a86d6acd9b31211654471511d5449dc52c25669719b9c68275a0b568675aaa1a51b29528a71529c6cab386c0eab04aec133b11a2c5084a0752c60530ad1d6c535adc1b2ab482c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible12Modes.m858.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨21,
      wordBlock 18 60 0x4654d999a7282ea530b13a6cd08458b9191051b2946f2520ad48336a9c1ab596ad85ca7072d2e9daca93c6ada5b11c2c4c9463792d2051ec99a90726ca9c90a93651616461591c50471511c6c4755128584b0959850661799a5866a61a8586a961aa996aa81aaa1a51b29c54a71b29d28b1422c50bb14aecc68b34a1181e519c1aa60475b2ad20 ++
      wordBlock 18 5 0x11728728cea435b36b6a5b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible12Modes.m858.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input18 : Chunk := ⟨22,
      wordBlock 18 53 0x119104a06d482b536a9901e646b5c1ad72d2eac64b11c2ccca66a41c1b5a537aa1b5a9366a520458591754461411c54471b12771641b99a58669719a9866e71a0b168675a8586a265aa996aa81cb8aa417a90eea54a2ace1b11a2c508b142ec528b34a926354a565aa60475b1a1b57292290dea8366c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h18 : BetaIrreducible12Modes.m858.check models[3]! input18=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input19 : Chunk := ⟨23,
      wordBlock 18 53 0x1c0b5458b926f1520cd4d4b700cdc87072a26911ba744a9d13a846eac64ab695176c52121a9b5705adc848726ca90daa86d6acd9ab48d161646159185e471511c6c4b0959856662619a5c66e71a09d682d5a99d6aa85cb8aa71b2c0eab04aec133b34a9181e4a0752d61530adc1aa475b1464866241c1b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h19 : BetaIrreducible12Modes.m858.check models[3]! input19=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input20 : Chunk := ⟨24,
      wordBlock 18 53 0x119184a0d5483366e51c03372d2e9d13a9182a4f1ab696c033b36a9916c66a41a9b5705adc9b2a837aa1b5a9366a520b06c918504a1612c2564179906e646719a5e66a619b9c682d5a19d6a275aa586aa65aaa06aa86905ea43ba9468b1422c50bb14a14c2b6a981c1aa72a214d6b686d5c1b27292290de⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h20 : BetaIrreducible12Modes.m858.check models[3]! input20=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input21 : Chunk := ⟨25,
      wordBlock 18 60 0x4b07546f251d254c2d66879a0766a999ab59700cdca8972d2e911ba54629ca8a76b2a074a81daa518ab462c02bb03dac470b1222c4a845db12d2051ec94c48686d1c16b72eca9c90a837acc48459511754471511c6c49dc52c25531a1905e641b1919c669719b9c6aa85cb8aa43ba946ca54a29c54b04aec133b31a2cd2a4b18290deab482c448 ++
      wordBlock 18 10 0x45b49171247055478a534aaa458b33a6cd0a4744126f1⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h21 : BetaIrreducible12Modes.m858.check models[3]! input21=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input22 : Chunk := ⟨26,
      wordBlock 18 57 0x1c88d518354973ab296c4e95252da07668695c033ab696c02bb1222cca84b481464e531219895705adc9b2a537aa4d9458591656471411c54471b11d544b0954c6864179906e68265a09d682c5a89d6a67690eea51b29528a71429c54b03aac12bb04cacc68b33a926354a0754c2ba7442a0f1535ada1b5a437aa0d9ab482c448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h22 : BetaIrreducible12Modes.m858.check models[3]! input22=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input23 : Chunk := ⟨27,
      wordBlock 18 60 0x51839c868722c1cb0ba44aea4e1b042ec4e945c41191849981281e51bc94749642b59a1e66d71a9186a999c0a9702b5c87072221cb4ba446e91aca846ec02bb00cec076b132527b5705adc1b572121c9b2a537aa1b545859185049dc5906c66159985e669719a5e66e71a09d682c5a0b568676906ea43ba946e460792635646b1464866241a1b5 ++
      wordBlock 18 5 0x2a5a5b12b6c5ad458552625⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h23 : BetaIrreducible12Modes.m858.check models[3]! input23=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input24 : Chunk := ⟨42,
      wordBlock 18 60 0xa8276c4e904b5813940656c199208d8c236408e9024f10956425a51132445ad1232848f21252e12d686b5a1c2d872b622f690bda4cad9332a9d12a744ea035a81d2a076a846eada5b00aec0cab132418da096d429b510dac496b8725694dea9366ad23b06cac44e053ba2c258b2964a0ba4172905ea41b2906eb04aac12bb04ca1a1e908cea0f1 ++
      wordBlock 18 10 0x497824a1112264c8d04e70146e0666823748b08e2c9d⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h24 : BetaIrreducible12Modes.m858.check models[3]! input24=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input25 : Chunk := ⟨43,
      wordBlock 18 46 0x898045ad888764b4ba9462c02bb00cc25b50a378436b111221290875b22adea7242a0deb312222a088a962c2590ac24a0ba417290eea51b29c54a71b2c12bb04cec508b14a2cc68056b018d608e961ca8888d64233932a0156c0637843b286b7a1c90a437aad20⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h25 : BetaIrreducible12Modes.m858.check models[3]! input25=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input26 : Chunk := ⟨44,
      wordBlock 18 49 0x1858089c045ad876b2901ea72a2a035b11c025b510ed44448125ae1290875b223b5a537814ee86a62222588ad62aa08ab862c258b29642b09282e905ea51b294eea71429c54a71b29d28b11a2c508b142ec52bb31a015ac08e94454b92a229d1008ed4456b872422ad9a8366ad20⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h26 : BetaIrreducible12Modes.m858.check models[3]! input26=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input27 : Chunk := ⟨45,
      wordBlock 18 60 0xa8276a0b5ab286c4e9b33a415ad08980227008bd824f10956425a50a46042701152445ad1232849aa8487a122e84aa212d686d721d94876b2223688982427092b264ca9a744aa01da80d6a076ab192c076b1326c4ceb33282320096d4456984a421ada875b243b2a537aa1b5053ba22a08aa662aa1a417a906ea43ba9c54a71b018d610bc843b2 ++
      wordBlock 18 11 0x4868051b8189806668285810cc21298875522226a517aa05e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h27 : BetaIrreducible12Modes.m858.check models[3]! input27=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input28 : Chunk := ⟨46,
      wordBlock 18 58 0x87056a4580898024f10a3c443aa126aa12d6870b61cad8b0764cad9332a9d12a744ea035a9182a518ab696c033b032ac470b12a2c4c9b332812de055ac29b511120496b84b7a1a9090eca4a48a436aa1b5ab48c299d86a622a998aa822aa18b09642b09282e9468b03aac132b14ac18d610bc8454b930ac18de0a36443b2115aec448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h28 : BetaIrreducible12Modes.m858.check models[3]! input28=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input29 : Chunk := ⟨47,
      wordBlock 18 58 0x111c048a8a86d01858ab286c40b0644023a4093c428f1848ba12d686b5a2af1908ae4daaa435a9d12a846ea518ab192c033b03dac42bb12a2c4c9b332acdaa055ac189008ed0496b86a42a0dea94822a988aa822aa18ab862ca19282e905ca41ba90eea7152c133b11a2c52b0a564454b8687a423392b2828d9115ae1adea437ac448⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h29 : BetaIrreducible12Modes.m858.check models[3]! input29=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

theorem span912 : BetaIrreducible12Modes.m912.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span858 : BetaIrreducible12Modes.m858.Ranked models[3]! BetaPrefixes.p331 0 26 :=
  (((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p331) input6 (by decide +kernel) h6))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p331) input7 (by decide +kernel) h7).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p331) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p331) input9 (by decide +kernel) h9)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p331) input10 (by decide +kernel) h10).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p331) input11 (by decide +kernel) h11).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p331) input12 (by decide +kernel) h12))).append (((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p331) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p331) input14 (by decide +kernel) h14)).append ((ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p331) input15 (by decide +kernel) h15).append (ModeRow.Ranked.leaf (j:=12) (ids:=BetaPrefixes.p331) input16 (by decide +kernel) h16))))).append ((((ModeRow.Ranked.leaf (j:=13) (ids:=BetaPrefixes.p331) input17 (by decide +kernel) h17).append ((ModeRow.Ranked.leaf (j:=14) (ids:=BetaPrefixes.p331) input18 (by decide +kernel) h18).append (ModeRow.Ranked.leaf (j:=15) (ids:=BetaPrefixes.p331) input19 (by decide +kernel) h19))).append ((ModeRow.Ranked.leaf (j:=16) (ids:=BetaPrefixes.p331) input20 (by decide +kernel) h20).append ((ModeRow.Ranked.leaf (j:=17) (ids:=BetaPrefixes.p331) input21 (by decide +kernel) h21).append (ModeRow.Ranked.leaf (j:=18) (ids:=BetaPrefixes.p331) input22 (by decide +kernel) h22)))).append (((ModeRow.Ranked.leaf (j:=19) (ids:=BetaPrefixes.p331) input23 (by decide +kernel) h23).append ((ModeRow.Ranked.leaf (j:=20) (ids:=BetaPrefixes.p331) input24 (by decide +kernel) h24).append (ModeRow.Ranked.leaf (j:=21) (ids:=BetaPrefixes.p331) input25 (by decide +kernel) h25))).append (((ModeRow.Ranked.leaf (j:=22) (ids:=BetaPrefixes.p331) input26 (by decide +kernel) h26).append (ModeRow.Ranked.leaf (j:=23) (ids:=BetaPrefixes.p331) input27 (by decide +kernel) h27)).append ((ModeRow.Ranked.leaf (j:=24) (ids:=BetaPrefixes.p331) input28 (by decide +kernel) h28).append (ModeRow.Ranked.leaf (j:=25) (ids:=BetaPrefixes.p331) input29 (by decide +kernel) h29))))))


end Seven.GateBits.BetaIrreducible12Rows6
