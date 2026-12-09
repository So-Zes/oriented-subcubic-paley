module

public import Draft.Core.GateRowsData.Suffix22121
public import Draft.Core.GateRowsData.Suffix22211
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible5Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible5Rows3

def input0 : Chunk := ⟨14,
      wordBlock 18 60 0x36c8ce6ce4d93939034f4895d955a3696d6c94ed25ad99a930b5002d6b4d50035c48d79239034e58539e28eb8c3ae7138404f0b53d64558d957515604d5840571515d545a10232808ea863ae18f38a528098a026a1b9ab24b40535614d7b23983939434f5b15c155a00e3a239481a62c69ab64e4055600e32062ec8cd4054e00d664e972566206 ++
      wordBlock 18 49 0xb6f25b6b25b59394a158588cac0d54136e7137714e60a5d5498e126cea2d2a4bb6135b44dba439e4937494f6895d6459b2969025a4696d648c8da32f68eb2652749686e5ac9989126b4c9ad726cad9b348b5282d614e5083ac2d56565614168585a50e32a08f294b7b235214d691⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible5Modes.m1152.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨15,
      wordBlock 18 60 0x4e40d3d225a3696d6c6c0adb9037600dda4cb5216dd95b807aed224f591575155dc558135654d5c545755167496c6b5b8806e609baa16ee91d84076649e19d7a101e8807a609e99a7a971ea897ae32b06eac3bab440ad306b4e9ad402bce2b44ced440b5306d500b744ae440b9402d1b5b5016dc954e50d5c1559839d890af489380359939d1b5 ++
      wordBlock 18 56 0x4dbc558586c2d5d05eb84adb03374076b033b407537514ddc538c256401678a5a40169035b551daa17a40ee585b9636ed2a4e04d661659959b1b56e88dd19d7a00eb133b437ae06eb83b936364dd253da255b45581b5b0b5bb6176e91e0ad7ad32b076ac3dabd12af68ad11bb9216ec644f09556565a161e898ad1a2e508⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible5Modes.m1152.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨17,
      wordBlock 18 60 0x9765662469a932b02bb40d6dd95b9016ed220ce9034c10d3a435ad0e308398214d1053741530455411654c599218d10638419614658d1a608699a8c89a3ae18f2b63ce28f3aa52809734a6280ad102b500af192bce2b43dad133b5102d500b734ae440b9402d405b725439431561462c68e88e5206ac4aee4480d5a468da8c81a5c959881ae0de ++
      wordBlock 18 51 0x327096972b1b50c9da6daa1614232b0b417ae12b9b5b2b033b40745270149da5d549ae326ca59b3aab485bb4a86448ac4ceb405b748ae06eb83b855491640c63a48f68a5a1b96b265d949ad326cadac1dabda2b40ced11bb9236ec648ca823ca594ac26a0b9aa66b468b9420624694ed25ad9⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible5Modes.m1152.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨21,
      wordBlock 18 60 0xd8d9366ca6e40dd80376932d485b7656e405bb48b3206cda475035d9b39b06e6c6b5b8806e609baa176101d9927a101e8807a609e99a7ae31eb9cac1bab440ad306b4e9ad402bce2b5102d4c1b734ae11bb9326e500cca033300ccd935280d4c035751d8c0363446c5adb803b46d6d405d837b620676242e4487a932bd22d5a45d1b5b837b316b ++
      wordBlock 18 47 0x1d05e7ac2ebca5b84af30b5d4b1b565674076e02e7654dda5c7a40ee58dbb4ab32e6cdac5b1b56e50dd19d781bab133ad016d0deb5616dc15b83bb3133cc5cf509dd481b616bd8b19b0766ed85d913782b5eb4cac1dabda2b446ed4c9b7652e48dcdc4b511bd5b4760ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible5Modes.m1152.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨22,
      wordBlock 18 60 0x96b665d959a9326c95cc0af3691d40d7601ed9b3832e60ce9034c10d6b438c20e608537415304554116348595318e1064c919524658d1a30869821a66a32c68eb863c2d8f38a3cea948da528094bda62809a86f3300ccd935280d4c035374d5d47609dd8a036300d8d1360ded99383943156163a2397057312bccc8350b50d5a63206972566206 ++
      wordBlock 18 55 0x64a89697360ee9b6a858508cac330b5d84ae5da5cc0cf501dd80b864881a40e5c54975526b8c9ae726ceacdac752460cc806448970966226cc4cf3173d42775206d85af660e1491059031644e3da29686e5a899ad326c2dcc91b3712cdd27511bd456f5244d5a2756d1d82b767128f2966a0bcca8353300e40e53b4⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible5Modes.m1152.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨24,
      wordBlock 18 60 0x3ac2d3c6c5595958505a16332a0d4cc0b5692dec8d48535a453d225765566ce5a3696d6ccc81b3691d8078b42d2d400e40d39400e70a39e28eb8c3ae71384055d4559435755167495a10330adcca033300ccd935280d4c035712d5d47609dd8a036300d8d136206d9938ba2335614e60e4e50d5c155a00f50b539014bb233501538035993b316b ++
      wordBlock 18 40 0x5b6b15858cc2d7612b2d214bae135304d54136e7137714e6093ce2ccb9b36b1d4918d40d3ab653953cc4cf3173d427762c62d204b63635b44dba439e4936364f68956f1571916c2dd446f515bd49d35689d5b475749d891366ca⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible5Modes.m1152.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix22211.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x2ab65291051ec9496b84b7a1d6c8b6564260254009616258d89b9c290b4c50031e28c79232c6d1676461011c54475511d6449d2527714a10128584b0952c2d5206e228088ac22a898aa662ae18b2962cad90a024a0b9286e4cd2933a8c52046122229025420960e26e30ca234583927514a1412c155200e42a093388c7b2475b0cb234593a2c95 ++
      wordBlock 18 27 0xcb5b45bda2dad31ea91910464611d5c876522260889c22af1909c242a892d2e4cca29034a5282961548135214148585250e122684ac212c625220a5b5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible5Modes.m1260.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0x458d91c5447551274949dc528404b0952c2d5206d495b641d99850661619880662619a5c66e719ba4682b5a0b568675a1ad6a201a8986aa25aaa172101c8807264a90f6a51029468a54029528a71b2a440b046ec468b1402ccd2b33aacd12b34a94d226aa46c1234583928504b055480366e329508a9122cce2475b19890686d690de4593acd22 ++
      wordBlock 18 16 0x536a9a8706ad65cb4b5204dc850a942116ce705adc9b272d8ea1b5a9366a520ab6551616⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible5Modes.m1260.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨3,
      wordBlock 18 60 0x84a421b4c875b22ad1909824b639368a90cea5222a520b368812f604e9024c90952448d21256c4992848da128088a0222b08aa262aa18ab262ae18b0962cad90a024a0b9286e4cd2a417a90eea43da9440a54029528a71529c64a9102c468b1402c508b14a2ccea88a429c4cab256c12304ed025691236a2c158ab6690deb11222c95a5122cd22 ++
      wordBlock 18 30 0x61601898096742858a8676aca586e324a03112a21b5c876522af192d2eada504e10258512308494312608499a8489a12c6a91a2a4c1a93a41488096d42910125ac49b2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible5Modes.m1260.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨7,
      wordBlock 18 60 0x72201c992a417a9076a43ba90f6a51029468a54029528a71529c64a9102a4c9b046ec468b1402c508b334acceab344acd2ac4a031300c4d9320adc8a832330c9a2726b1c9d272771d046f412bd056f4173d0a03470ad1c49904e6aa469c4cb048f2095d1c899b8c72242a448b338b1320c9d45a1b5a437b416b66931a890a5122cd22c9a474320 ++
      wordBlock 18 17 0x19076661419898669719a6466e719ba4682b5a0b568675a1ad6a101a8586a201aa896aa85c840⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible5Modes.m1260.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨8,
      wordBlock 18 60 0x4b78136c0936425b50a440496b126ca1b4c8ab462d95909824da2c437b136cc5b3b4163d098012f604d9024c90952425ad1256e123684bda228088ac22a898aa662c258b0b6428090ac24a1b9334a4ceac4a0320adc8a0322a0c8c032330c9d272771d04af4280d1c28144810c821a4c88a43164ed1c8a4ce2c9d4742a08ab672320d05af2691 ++
      wordBlock 18 28 0x9284c1858111a04528c595b167686e324a030646029188765242a89332a4daac407b102ed00cc12c60930425410961449431254c49821266a122684a831344⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible5Modes.m1260.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨10,
      wordBlock 18 60 0xc437b1290c4db3426025400963626e709ba4290b4a500314a0c70a31e28c7923286ccb1b458591676461011858471511c64475511d6449d2527714a1612c2d5206d48405256f1280c82b72280c8ac32300c8cc3411bd04af4173d0c00a691314811848c593b2095d1c88950825838a4053288d160e4b0571320c9d4742a031ec91d6cc8c83416b ++
      wordBlock 18 17 0x310ee4b6971310296354850c4cc3134425220a5b52ab64cb6349b452d9551ec94848525ad4da2⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible5Modes.m1260.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix22121.fits)
  all_goals decide +kernel

theorem span1152 : BetaIrreducible5Modes.m1152.Ranked models[3]! BetaPrefixes.p33 6 12 :=
  (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input5 (by decide +kernel) h5))))

theorem span1260 : BetaIrreducible5Modes.m1260.Ranked models[3]! BetaPrefixes.p33 0 6 :=
  (((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11))))


end Seven.GateBits.BetaIrreducible5Rows3
