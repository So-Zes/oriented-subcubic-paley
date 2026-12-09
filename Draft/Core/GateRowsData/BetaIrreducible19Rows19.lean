module

public import Draft.Core.GateRowsData.Suffix21221
public import Draft.Core.GateRowsData.Suffix32111
public import Draft.Core.GateRankedSpan
public import Draft.Core.GateRowsData.BetaIrreducible19Modes
public import Draft.Core.GateRowsData.BetaPrefixLists

@[expose] public section

/-! # Scalar-representative centre-word blocks -/

namespace Seven.GateBits.BetaIrreducible19Rows19

def input0 : Chunk := ⟨344,
      wordBlock 18 60 0x5a6a8d6d65b6ab32f6358793c352d0c4b5612e8c4eb032ed84e42d39214eacc4dd29595b573515d9459b296c2dd4a1b52f4d4c036300d8d90ebac573d16962d840f62882d684b7012de84b7a22dea8bb0135c04da3136c0cdb1336e50e41d4dd85694a5b0756d4a5b5733681d444f608dd8d70bba135e453d625a56b30aed9d293962cc21b5083⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h0 : BetaIrreducible19Modes.m1108.check models[3]! input0=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input1 : Chunk := ⟨345,
      wordBlock 18 60 0x55919662a5a0a968ca5b32b3066d4b53535c2d414bb6135c58e5ad3a86d581b5664d5d9459b296c2dcc99b511bd4bd35306d5bc76300d8d90e595573d16862d4d30b5a12dea8da3336c0cdb9439074e51d4d91936664dd85382a560cd66425a5296c1d5b1096d4a5b5333702d444f635cd9c08b5a92ee84d7914e1093c625a06b3306d9d2b6105 ++
      wordBlock 18 3 0x13da5cc3d93c35⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h1 : BetaIrreducible19Modes.m1108.check models[3]! input1=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input2 : Chunk := ⟨346,
      wordBlock 18 59 0x13da52d694ba8139ea8eb0357571694bcc19b608b2d204d79236e8ce42d396b5595b5664d68435b0b73266ccc03515bd49135274d5a2763642d444baa93965539a2cc417534cd820cb62e2ec04da3336c0cdb9339474e7024d8b936464d9995833571116c1d5b1116d4ccc59b3681cdc0b3761d444f5681d9c0958435a068d511d420f634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h2 : BetaIrreducible19Modes.m1108.check models[3]! input2=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input3 : Chunk := ⟨347,
      wordBlock 18 54 0x5a0af3036cc8d8ea2b36a113c455591b52d42ed84da1c39214ea1b4f19557915606d595b5765166ca5a10f302ecc91b3266d456f56d1d5d2760add856cea2c5a58b3046d410cda3336e51362e4d9193666560cd5c445a5296d4a5b5333166d8234b5a92ee84d7913a8715843d4a136284d9d28d5914e58b628c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h3 : BetaIrreducible19Modes.m1108.check models[3]! input3=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input4 : Chunk := ⟨348,
      wordBlock 18 60 0x358793c752d0c4b6862e8c4ba8139ea96ccd2d414e42d39334ea193aa30eba44d8d93c644f195581b5664d5d945a4096c2dd446f5689d5c4b60add9c48d4d1356413860cc4175086d4a30b7a22dea8d431368c4db0336c4ce41d39c09382a560cd5c445b0756c445b11732aecdaa75113d823767025a06b30aecca1b5284d8a10ba2939c6b6105 ++
      wordBlock 18 2 0xcdbdb56d6⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h4 : BetaIrreducible19Modes.m1108.check models[3]! input4=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input5 : Chunk := ⟨349,
      wordBlock 18 60 0x3a8acb4312e8c4ba81cc19b614b2d204d71636870e42d39214e4cd39b2936765606d595b59b2969025a56d6c2dccd935306d5a2756d1d5c5b60add856f6364d9b2b6712353455963d410f5086d441b534c2d8b8d431368d0e41d4d91936664dd9958735711166425b0716c425b5333166cdaa7608d4f1895843ccc18ba294e1895c34cc21b634c⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h5 : BetaIrreducible19Modes.m1108.check models[3]! input5=true := by
  apply ModeRow.check_shared (columns := Suffix32111.fits)
  all_goals decide +kernel

def input6 : Chunk := ⟨0,
      wordBlock 18 60 0x518d9467651d25482b520cd48705252d4c2d8487a122e84aa212d68686e1c2d872b61cd2888da2a1b8abc62c1d908da42a8928ce4ac9930b64cca254449719268a49ba92a688ca2c45865261a49d6928624b1c9434c853462c3290a324aac930d24cf425654971a29e892c74535324aa9930d49510258789bac328ad161e49d6528604b0d64cf2 ++
      wordBlock 18 33 0xc1ad4456e20f626c4d266693234971e26c6526724b1d54c32868b242c892aae4cac25460979226c6c9b9429074a43529460a5a5298d8aa1b2ac6caba431ea91c2d499d928704a56d2d64⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h6 : BetaIrreducible19Modes.m2404.check models[3]! input6=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input7 : Chunk := ⟨1,
      wordBlock 18 60 0x52d314c2c652a5c28872a31caab72eadcdaca5b46ac75ab3d6c274470b51d5c499d92761518d94749520ad4833521c1494b530b598a8681d9a1a56a1c1aa64701d9c0ad706b5c888726a9ca89a446ea076a83daa460a91c2a4f1a9462ac64b1326ccca45865275a4a1899ba9a5446a71ab33d12c7453531161e49d659bac6a182ccf266aa5a9a2 ++
      wordBlock 18 31 0x29cd5b1336c2ce44079aba16b695c0ab706adca8ba447a96d6a64629cd4a83d6a11dab196c073b1322c6ca47075266670236a06646d6526724a069295a4b1d52d62509d14a2b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h7 : BetaIrreducible19Modes.m2404.check models[3]! input7=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input8 : Chunk := ⟨3,
      wordBlock 18 60 0x4d70139404eb015ad06348195b0664824f10958425a50a56c42f6113244549116b448ca123ca121e848ba12a884b5a1a1b870b61cad8734a22f68a86e2af1908da42a890bda4c2da435a911ba54629cd2a81daa11ba9182a470a9462ccca05d66428c928b24cf4a9c6accf4055661ad1ab1d2ad1a90a224a2bb33c814d10a688434c86aa6cc74 ++
      wordBlock 18 28 0xa646ec4cd05b584b4b91b2a4a8ba447aa0f5a8476ac65b01cec6ca05b4427590b68a161e89bca42c892a324aab92b324caca5b46a6f2aa182a91aab1d6acf5⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h8 : BetaIrreducible19Modes.m2404.check models[3]! input8=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input9 : Chunk := ⟨7,
      wordBlock 18 60 0xd023594a96b689caab72eadcdaca5b46a6f2ab1d6acf5b09d3171ec5d7b1b59ca46b4b4c646b59b94681d9a8706a991c076702b5c888722a1c9aaa446e9518a744aa076a846ea470a93c6c0f6b11c2cccac42b7111bc4aa31310c4c63135cc5c4b211bc8c632761d02b742a8d1a259ba9b33d3275ad0a31caa9ab1d19bac6a18342886a68a94d1 ++
      wordBlock 18 49 0x1c4a9712b5c873a646ea274a89daa51dc4477135ec646b191bc8d9b2b5bd12b74549d1d3b494b65646c2ccca58995956a1ca9519b0b3b2963d0ab190ae67651a07568981ada5701cdc1ab72a2e96d6a83d6a11dab196c073b132310aec457b2b61d12234b4ba819ac0cec444f2163⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h9 : BetaIrreducible19Modes.m2404.check models[3]! input9=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input10 : Chunk := ⟨8,
      wordBlock 18 60 0x4e5018d20656c22f608d9024f109564256109694295b10bd845ad12328494b126aa121e848ba12a884b5a1c2d872b61cd2888da22f68a86e2af1908da42a892a264c2d9332b10adc446f115bc4d73211bc856f2364c9d8740ad12eb22c32928b24aac930d3275ad0a3043ac868af16a98b0d64288928ae4cf2c9d6414d10a688434cc5d67271a ++
      wordBlock 18 42 0xad8e4035903db131ec4d7b2366d12b7468ed2220199012d2e2035900ce46ca92a2f111ec5c5b2360cad8740abd1223474ac444f408d05340159009bc829a00b6884b4c8587a1a19868b21aac89bca42f492aae4acc932b31510c5c47175e⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h10 : BetaIrreducible19Modes.m2404.check models[3]! input10=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input11 : Chunk := ⟨10,
      wordBlock 18 60 0x26c6c9b94290d4a51829694a6362a86cab1b2ae90c63631ea8ca33470b51d5c498d926764a06d2870518d94749520ad4833521c1494bc42b7111bc456f12a8c4c631712c846f2364c9d8740add0aa34689254449a2926ea4a9a2328b1275a4a5892c32c6aa7428c25c689a2b4a58c95104587928604b0d7275929c68cbac45d654c74c5d67271a ++
      wordBlock 18 38 0xc4454a5a0c4abb2366d1524a035298c4c0334b19710aec447b1716c84772b61d12a34b4b26c4d2666c444c95a926864a91a336b11b59498c926724b1892c754b5894274530b14c32c52a7171ec6d67291ad2d3095ad⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h11 : BetaIrreducible19Modes.m2404.check models[3]! input11=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input12 : Chunk := ⟨14,
      wordBlock 18 60 0x2d8b8b7022dea8bba435c48d792368ccdb0336c4cdb9439074e5003ac6d362e4d91937614e1013c644f5915676560cd58405711167495a1016c1d5b572322e8ca023cad948da528094bda5a8196bc65cd29aa266ac99b0766c859b234b1035811a3aab94214bbac35441386059919675998a20e71a2e8acd595398793963570d5661e970d662ce ++
      wordBlock 18 9 0xb9a24ed8d634c8c0ae54d198b3266ce2d0b4b500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h12 : BetaIrreducible19Modes.m2404.check models[3]! input12=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input13 : Chunk := ⟨15,
      wordBlock 18 60 0xb9c69362e4d99937614f19158335a101695b5b0756c445b5316d5c6c199b9aa76201d992769d1da8176e51e08d7a101ea447aa26b500af40ad076b444ed440b53c6dcd2b9326e500bb112ecca4e8ad5c756e18dbaab75655e086b4116d105b5356dcf5b8b39382b4e181664659d65b08574656d510b833ae1036e6893963570d5661e74216b103 ++
      wordBlock 18 10 0x571c9d870b51c1b1ab6e98dbba36eea5e246b43d6e6ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h13 : BetaIrreducible19Modes.m2404.check models[3]! input13=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input14 : Chunk := ⟨17,
      wordBlock 18 60 0xcd9039aa14bd854f118d7065491a328695b8c8ba32808ea063c2d94a0252f6968ce5a8196b465af19734a62809a86e6a899b0766c8d9b32ab066ad102b500af192bd02b444ed500b734ae11bb9102e4c9bb112eccabb46839a315354634e8eaae50859987ad045b44165c85b411ad510b73cae0ce0e68854d1ac1183963156563a2b970d6b103 ++
      wordBlock 18 18 0x1ad706559af112d0d6b51c2e5180ed8c66ce98216628699b3ad075b73d2dd15b8116e11eb9b3ae71a⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h14 : BetaIrreducible19Modes.m2404.check models[3]! input14=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input15 : Chunk := ⟨21,
      wordBlock 18 60 0xd9a3b675a6c2b5b9aa741d9d992769d1da8176e51e8407a201ea89ad402bc64b41dad113b53c6dcd2b744ae11bb9102e4c9bb112eccabb46b30adcca033364cdaa73702cdd875300d5c4b635cd9a2767496e18dbaab6eeadd595b5356d515b71d6e2cece58f628ed9c79b8606c119b9a26eaa6b046b440ed4d1d8217634c74215e046ac40ee046 ++
      wordBlock 18 21 0x2eccdcdd9b5b136c695b8a8b435ad470ccaa3614bd8c61b1ab741d5d485b41d6d0f5b7456e246cc2af611ed857b6286⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h15 : BetaIrreducible19Modes.m2404.check models[3]! input15=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input16 : Chunk := ⟨22,
      wordBlock 18 60 0xd5217615ed8a1b668ed9d3b675a0cd9033a40d58435ad0e6a852f616348599218d7065491a56e322e8ca023cad94a0252f6968ce5a8196b465af19734a62809a86e6a899b0766ccacc2b73300ccd9336a9cdc0b5113d4a035300d5a0757120e68c54d59987b6106972165cf29887b3163d840f6288d9d6454d118d33634cd9c683963156563a2b ++
      wordBlock 18 26 0x9b06a6c848eab35510d9a183daa15b446b4c8c0ba56f1992166a1c9aa333902d640c33ac0d69632a89aa0763180ed8c5d95940d65cf498a1a66ce⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h16 : BetaIrreducible19Modes.m2404.check models[3]! input16=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

def input17 : Chunk := ⟨24,
      wordBlock 18 60 0x2d6b4b7aa358d8d712368ccdb0336c4cdb9439074e5004d8b936464d99938404f0b53c64558d95676560cd58405711167495a06d68405a56d6c1d5b53330adccc0336a9cdd875113d4a035300d5a075712d8a03668939c795c75d44176106d8a38bbac35441382b4e1816646cc2173163d840f628839c6b6085d8d30ba2b35654e61e4e58d5c35 ++
      wordBlock 18 25 0x150462d6a4d7914f189601dcca1b6b5c5a52f32a8d8c60b9a2340d4d5914c1193962540d5601eceaa75485d847b615ed8a1b6306d9d68b500⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem h17 : BetaIrreducible19Modes.m2404.check models[3]! input17=true := by
  apply ModeRow.check_shared (columns := Suffix21221.fits)
  all_goals decide +kernel

theorem span1108 : BetaIrreducible19Modes.m1108.Ranked models[3]! BetaPrefixes.p331 130 136 :=
  (((ModeRow.Ranked.leaf (j:=130) (ids:=BetaPrefixes.p331) input0 (by decide +kernel) h0).append ((ModeRow.Ranked.leaf (j:=131) (ids:=BetaPrefixes.p331) input1 (by decide +kernel) h1).append (ModeRow.Ranked.leaf (j:=132) (ids:=BetaPrefixes.p331) input2 (by decide +kernel) h2))).append ((ModeRow.Ranked.leaf (j:=133) (ids:=BetaPrefixes.p331) input3 (by decide +kernel) h3).append ((ModeRow.Ranked.leaf (j:=134) (ids:=BetaPrefixes.p331) input4 (by decide +kernel) h4).append (ModeRow.Ranked.leaf (j:=135) (ids:=BetaPrefixes.p331) input5 (by decide +kernel) h5))))

theorem span2404 : BetaIrreducible19Modes.m2404.Ranked models[3]! BetaPrefixes.p33 0 12 :=
  ((((ModeRow.Ranked.leaf (j:=0) (ids:=BetaPrefixes.p33) input6 (by decide +kernel) h6).append ((ModeRow.Ranked.leaf (j:=1) (ids:=BetaPrefixes.p33) input7 (by decide +kernel) h7).append (ModeRow.Ranked.leaf (j:=2) (ids:=BetaPrefixes.p33) input8 (by decide +kernel) h8))).append ((ModeRow.Ranked.leaf (j:=3) (ids:=BetaPrefixes.p33) input9 (by decide +kernel) h9).append ((ModeRow.Ranked.leaf (j:=4) (ids:=BetaPrefixes.p33) input10 (by decide +kernel) h10).append (ModeRow.Ranked.leaf (j:=5) (ids:=BetaPrefixes.p33) input11 (by decide +kernel) h11)))).append (((ModeRow.Ranked.leaf (j:=6) (ids:=BetaPrefixes.p33) input12 (by decide +kernel) h12).append ((ModeRow.Ranked.leaf (j:=7) (ids:=BetaPrefixes.p33) input13 (by decide +kernel) h13).append (ModeRow.Ranked.leaf (j:=8) (ids:=BetaPrefixes.p33) input14 (by decide +kernel) h14))).append ((ModeRow.Ranked.leaf (j:=9) (ids:=BetaPrefixes.p33) input15 (by decide +kernel) h15).append ((ModeRow.Ranked.leaf (j:=10) (ids:=BetaPrefixes.p33) input16 (by decide +kernel) h16).append (ModeRow.Ranked.leaf (j:=11) (ids:=BetaPrefixes.p33) input17 (by decide +kernel) h17)))))


end Seven.GateBits.BetaIrreducible19Rows19
