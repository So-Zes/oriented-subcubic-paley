module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible12Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible12Rows5

def input0 : Chunk := ⟨17,
      wordBlock 18 60 0xba36832e60d30434e90d50435ad0e308398214bd8534414dd0594318d10638419524658519634695b8c89a32e68ea863ae18f0b63ce294a0252f698a026a89ac1bab0eead306b500af38abceaaf4aad076b44ced440b5402dc54b734add12b846c356b14ed6320394816bd23b913ae64e0e50c62c68e88e62c6ac4aee05e14ed068daaf48a5c95 ++
      wordBlock 18 32 0xba46057b51661466ca8f2a656f1ad11ad0f1b5b46d903b744c58c21660a52b09a82e6a990ed8c599519b3a3c2b940d65203948d65c919807a6a1e9ab3a6adaae40ee446b9132e6ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible12Modes.m2370.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨21,
      wordBlock 18 60 0xd5215b8406e201b9826e991bba4741d9d88076649e09d78675e8807a669ea5c7ae31eb9cac1bab0eead102b4e9af38abceaaf4aad076b43dad133b5102d4c1b5402dcd2b744ae11bb910330adccc035173d4dd356b1d5d47611bd8a036300d8d136689d9d25d89577255ea4eaf48ee44eb993b3b23d5a55d0b576242b12bb817ae448cc4af3320 ++
      wordBlock 18 36 0x74ed6e8decd5add5857a922e2c6ce50f58906e11ad503d8a15d8507a161ea99ad4a2bc6cb942332a0d4ac3533076215d89177655e846ad40ee246b911ae44cb933ae6ceccc0f3322ccd8f3903ced8f5285⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible12Modes.m2370.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨22,
      wordBlock 18 60 0xd6b438c20e60853741530455411634859431654c634418e1064c91952465851963469821a66a32268cb1a32e68ea863cad8f38a3cea94a0252f69734a62809a86e6ac9cc2b73280ccc033364d44cf5173d4c0356b1d5c4b5771d846f615bd9a2767490d5ae32039481654059ab7b3b23d5a563a239481a5c1598b1b3320d42d43569d5a465c95 ++
      wordBlock 18 41 0x35500d940369181ab7a64068f08e660ecc5b356901953256f1d9217668dd9d3065411a50e52b09a82e6a99d4ac064ce19b3a3c2b940d65203948d65c919807a66ce9ab3b3322ccd8f3569ce40f3b63d521432e60ce9034c10d3a43541⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible12Modes.m2370.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨24,
      wordBlock 18 60 0xccc0f33632d400b5ad2ee90d500358d8e40d39614e58d39e28eb1b3ae30eb9c4e1013c2d4f1913d64559d9575155dc558135650d5953571515d545a06d68405a56f30adcca035133d4a035300d4d135374d5ac7611bd9a27670ad9d24b803346d4d7b54f5ad58055881b3b23d5a54b40535614d7b2398395c15cc4af50b539014bb2335015664e ++
      wordBlock 18 34 0xdad64d8053a018bb20cc5b13266540cf30a9cd2a73b61d846b615c3942156165a1633344d4cc0b42b2ec88bd223600cdd953a879302b4e0193d634f5a550355807968055a07968465a9333169⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible12Modes.m2370.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨0,
      wordBlock 18 60 0x298d8ab1b2ae90c42d31420c528316b4c63631c28c73231e29181b4614118584656d1c2d471511c6c475512636499d927714a06d295b4b0952c64519d94749530b61a1b872b61cd2888da22a088ac222f68a86e2a998aa862ae1908da42f692a264c2d932b64cea255a4969131ed128da4b48a2ada90ed24a4c32e3117518b388c7b2475b22ad9 ++
      wordBlock 18 60 0x8b08c9ade49ed64d6b29bd8c42e31cc1181d531a14dad86d6e22338aa624ace250b896d62ad84c4884607919104a0752da551b2a1d94888d62260908ce4b4b31034c60e4604d1c155183a1c158889a2a23252a496d12ab64ab20316b116d146565291a4b689464851ec94d6b536b21c90875b222f2909d24b4c250b495ad25e489a1b26c6c9b9c ++
      wordBlock 18 2 0x328391615⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible12Modes.m912.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨1,
      wordBlock 18 60 0x4656d1c2d471511c6c47551263649dc5281b4a161295b4b591463651d254c2d646b59850661619898666499a5c66e71a07668275a0b568675a8586aa65aaa16ae91c076702b5c1ad72a26905ea41ba911ba51a29c54a71b2ac64b03dac12bb1326c508b14a2ccea4a3692d22519319891706d290d945d45464e6a669cb8ca53a6a0de66242ad22 ++
      wordBlock 18 55 0x1291b66159985e6a999ab63a56b6a074b1236c50bb14aec5ad49cc9ab236ae6a9c95b01b2c1b5460792635519c146ca536a9901e640b9aa606ad65ab61700adc03372d2eada5b00cd1c15b01b9195949bc9291a5192147b2535ad9b596a469c16b706c9ca4872d3294a9a7346a1b5ab482c07445959181b461411858⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible12Modes.m912.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨3,
      wordBlock 18 60 0xa52a69cd1a8366a1b5ab482c074b36b015ad0656c199208bd8236408e90295b10bd844c91152445ad8686e1c2d872b61cd288a822a1b8aa862ae18b296423690ac242f692a264c2d932b6905ea41ba90eea446e9468a71529c6ca83daac64b03dac133b1422cceab34a818d98ab6a4a4ca4364299a8b38aace28ab66c448055a443b486b66ad22 ++
      wordBlock 18 58 0x6178289d1113814ee0646a1b9c8ad724276a41b2a074a8276a0b5b1236c4adb142ec52b88eca22e288ed2c1b5b113818d6064401918089c042708687a4b4b930ae9d94a80d6ada5b00aec033116361c1588b9a2a230624018de0656422f208c8023b50a46843b211120454c115ac45ac86b7a1c90872a61d6c88bca2da292d324dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible12Modes.m912.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨7,
      wordBlock 18 60 0xb36b3116cc5a43211ac9bc991ad661419858666499a5c66e71a09d68675aa646aa65aaa1a417a906ea43ba911ba51a29c54a71b29cd2a846ec0f6b11a2c4c9b1422c528b33aacd2ac456f1712c856f22a0c8ac32330c8d9326b1c9dc7412bd04cf4689d1c2b4732d1d259891686c9c1b4b11331169c8c89a99a706d6a0deab38b1751d0dd19890 ++
      wordBlock 18 49 0x1985e6a999ab637282e9d13a7656ac25b142ec52bb30b6cdadc585b2266c8a9722b5c98db26f6d18db468dd1b3b46f664079902e6ad65ab6172a21cb4ba76529dacab182ada5b00af16d6c5c43201dc80d74688d1b2b46f266d65aba2705adcb4ca52a69cd1a8366a1b5ab482c074⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible12Modes.m912.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨8,
      wordBlock 18 60 0x115ac45ac86b7a1ca98b68a4dacc4567116cc9bcb4274d1d3015ad06348195b08d9023a40a56c42f61132445ad8686e1c2d872b6223688a822a1b8aa662ae18b29642b090bda4a8992b264c2d932b64ceac42b7111bc5c4b211bc856f22a0c8cc3412bd05cf470ad1cc8456c8ab6a43b49293323228b38b116bc5d462ad9055a428da10ed31691 ++
      wordBlock 18 40 0x51b8452b1133a1b9c909db412a88eca4c6cd193818d60644029188687a1d94876b24a88c407b102ec5b5b201dc80d7427008b98458d873aa22e6c427740b5055b018d106378195908bc8232008ed428d90a46843b211120454c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible12Modes.m912.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨10,
      wordBlock 18 60 0xc437b1159c45b31690c9bcb4274d1d30942d256b4961625e489a1b26c6c9b9c298d8aa1b2ac6caba4310b4c508314a0c5ad31c28c78a32c2d161645959185046161195b471511c6c47551267649dc5281b4a161295b4b0954676c446f209dc856f22a0c8ac32771d04af470ad1d249ad931ed11d6949ec928da4b48b416c32e33116b29ecb1691 ++
      wordBlock 18 42 0x252b4a6f62ab84c6c9476551dadc899b2276c8bdb40a9d04cb423626a6518da46547213226878a6f12ad84c488498d52da5536ab115cc5b58c40d31635181347055460ec84cf2173d02d494a92ab64ab20316b116d1465654648535ad4dac⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible12Modes.m912.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨14,
      wordBlock 18 60 0x9a87a6a4c9ab3a6ada2d0b4b5002ee90d500358d8d79239034e58539634e78a3a86ceb1b3ae30eb9c4f0b5567655d4557715604d59435654d67495a06d68405a56e32268ca0232c68cb9a3cad8f38a3cea94a0262802d00cd7b5390193d6b5601632039ab78d58535ec939434f5b15c158e88e520698b1a6ad92ec8cd4054e00d664e972566206 ++
      wordBlock 18 25 0xea0e558563c232d2a5691a949d0d732394213c6c5614232a09aa64d63535a44d7b44e0193c2b4f4893d69558d63c2b9480e53b4972466205⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible12Modes.m912.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨15,
      wordBlock 18 60 0x4e1013c2d4f591563655d4557715610159435654d5c5459d25695b6c1b9b0ad6c6b5b9826e991baa176101d99278275e19d7a101e8807a669ea5c7aa25eb8c7ae72b06eac3bab4c1ad3a6b500af192bce2af3aad0f6b44ced440b5306d500b734add12b846d68066e00dbb2376255ea4eb46d6d405b91395c155a00dd890b8179380359939d1b5 ++
      wordBlock 18 34 0x57141eb4bad111e85e7a92166cab80753c6c55959585076141e8587aa66b468ad4a2bc6cb942138064f4893d6357655681e5a369b02b6ed8dd1b476246b02bad40ed485b7656e01eb9016e44c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible12Modes.m912.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span2370 : BetaIrreducible12Modes.m2370.Ranked models[3]! BetaPrefixes.p33 8 12 :=
  (((ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append (ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1)).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3)))

theorem span912 : BetaIrreducible12Modes.m912.Ranked models[3]! BetaPrefixes.p33 0 8 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5)).append ((ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append (ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7))).append (((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9)).append ((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11))))


end Seven.GateBits.BetaIrreducible12Rows5
